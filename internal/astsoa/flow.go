package astsoa

import (
	"github.com/microsoft/typescript-go/internal/ast"
)

// FlowIndex identifies a flow node within a FlowArena. 0 is nil.
type FlowIndex uint32

// FlowListIndex identifies a flow-list entry within a FlowArena. 0 is nil.
type FlowListIndex uint32

// FlowData is the pointer-free arena form of ast.FlowNode (design doc §7).
// For FlowFlagsSwitchClause and FlowFlagsReduceLabel — whose AoS Node field
// holds a synthetic data node — Node is 0 and Aux indexes the Switches or
// Reduces slab instead.
type FlowData struct {
	Flags       ast.FlowFlags
	Node        NodeIndex
	Antecedent  FlowIndex
	Antecedents FlowListIndex
	Aux         uint32
}

// flowListEntry is one element of an index-linked antecedent list
// (ast.FlowList). Next=0 ends the list; entry 0 is a sentinel.
type flowListEntry struct {
	Flow FlowIndex
	Next FlowListIndex
}

// flowSwitchData mirrors ast.FlowSwitchClauseData.
type flowSwitchData struct {
	SwitchStatement NodeIndex
	ClauseStart     int32
	ClauseEnd       int32
}

// flowReduceData mirrors ast.FlowReduceLabelData.
type flowReduceData struct {
	Target      FlowIndex
	Antecedents FlowListIndex
}

// FlowArena holds one file's control flow graph. Flows, Lists, Switches,
// Reduces and FlowOf are pointer-free; the three per-node maps are
// integer-keyed and integer-valued, so their buckets are noscan.
type FlowArena struct {
	Flows    []FlowData
	Lists    []flowListEntry
	Switches []flowSwitchData
	Reduces  []flowReduceData

	// Side tables for what the AoS binder writes into nodes.
	FlowOf          []FlowIndex             // FlowNodeData().FlowNode, dense by NodeIndex
	EndFlow         map[NodeIndex]FlowIndex // BodyData().EndFlowNode / SourceFile.EndFlowNode
	ReturnFlow      map[NodeIndex]FlowIndex // ReturnFlowNode (ctor, fn, static block)
	FallthroughFlow map[NodeIndex]FlowIndex // CaseOrDefaultClause.FallthroughFlowNode
}

func newFlowArena(nodeCount int) *FlowArena {
	return &FlowArena{
		Flows:           make([]FlowData, 1), // 0 = nil
		Lists:           make([]flowListEntry, 1),
		Switches:        make([]flowSwitchData, 1),
		Reduces:         make([]flowReduceData, 1),
		FlowOf:          make([]FlowIndex, nodeCount),
		EndFlow:         make(map[NodeIndex]FlowIndex),
		ReturnFlow:      make(map[NodeIndex]FlowIndex),
		FallthroughFlow: make(map[NodeIndex]FlowIndex),
	}
}

// ── flow node construction (ports of Binder.newFlowNode* etc.) ─────────────

func (fa *FlowArena) newFlowNode(flags ast.FlowFlags) FlowIndex {
	i := FlowIndex(len(fa.Flows))
	fa.Flows = append(fa.Flows, FlowData{Flags: flags})
	return i
}

func (fa *FlowArena) newFlowNodeEx(flags ast.FlowFlags, node NodeIndex, antecedent FlowIndex) FlowIndex {
	i := fa.newFlowNode(flags)
	f := &fa.Flows[i]
	f.Node = node
	f.Antecedent = antecedent
	return i
}

func (fa *FlowArena) newFlowList(head FlowIndex, tail FlowListIndex) FlowListIndex {
	i := FlowListIndex(len(fa.Lists))
	fa.Lists = append(fa.Lists, flowListEntry{Flow: head, Next: tail})
	return i
}

// combineFlowLists mirrors Binder.combineFlowLists: copies head, shares tail.
func (fa *FlowArena) combineFlowLists(head FlowListIndex, tail FlowListIndex) FlowListIndex {
	if head == 0 {
		return tail
	}
	h := fa.Lists[head]
	return fa.newFlowList(h.Flow, fa.combineFlowLists(h.Next, tail))
}

// setFlowNodeReferenced mirrors the free function of the same name.
func (fa *FlowArena) setFlowNodeReferenced(flow FlowIndex) {
	f := &fa.Flows[flow]
	if f.Flags&ast.FlowFlagsReferenced == 0 {
		f.Flags |= ast.FlowFlagsReferenced
	} else {
		f.Flags |= ast.FlowFlagsShared
	}
}

// addAntecedent mirrors Binder.addAntecedent: append-if-absent at the end.
func (fa *FlowArena) addAntecedent(label FlowIndex, antecedent FlowIndex) {
	if fa.Flows[antecedent].Flags&ast.FlowFlagsUnreachable != 0 {
		return
	}
	var last FlowListIndex
	for list := fa.Flows[label].Antecedents; list != 0; list = fa.Lists[list].Next {
		if fa.Lists[list].Flow == antecedent {
			return
		}
		last = list
	}
	entry := fa.newFlowList(antecedent, 0)
	if last == 0 {
		fa.Flows[label].Antecedents = entry
	} else {
		fa.Lists[last].Next = entry
	}
	fa.setFlowNodeReferenced(antecedent)
}

// finishFlowLabel mirrors Binder.finishFlowLabel. unreachable is the binder's
// per-file unreachable sentinel.
func (fa *FlowArena) finishFlowLabel(label FlowIndex, unreachable FlowIndex) FlowIndex {
	antecedents := fa.Flows[label].Antecedents
	if antecedents == 0 {
		return unreachable
	}
	if fa.Lists[antecedents].Next == 0 {
		return fa.Lists[antecedents].Flow
	}
	return label
}
