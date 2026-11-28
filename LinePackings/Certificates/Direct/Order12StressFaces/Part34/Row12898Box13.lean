module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.box12898_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.box12898_13_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.box12898_13_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.box12898_13_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.box12898_13_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box13.box12898_13_gram100

/-! # Gram checks for row 12898 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12898_13_gram39 : Tree 12 := .split 0 0x0 6 7 (50342003818983) box12898_13_gram40 box12898_13_gram57
private theorem box12898_13_gram39_checked : box12898_13_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram39_run box12898_13_gram39_left_eq box12898_13_gram39_right_eq box12898_13_gram40_checked box12898_13_gram57_checked

def box12898_13_gram38 : Tree 12 := .split 0 0x0 7 8 (159974496944795) box12898_13_gram39 box12898_13_gram84
private theorem box12898_13_gram38_checked : box12898_13_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram38_run box12898_13_gram38_left_eq box12898_13_gram38_right_eq box12898_13_gram39_checked box12898_13_gram84_checked

def box12898_13_gram37 : Tree 12 := .split 0 0x0 6 7 (73001715535639) box12898_13_gram38 box12898_13_gram91
private theorem box12898_13_gram37_checked : box12898_13_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_13_gram37_run box12898_13_gram37_left_eq box12898_13_gram37_right_eq box12898_13_gram38_checked box12898_13_gram91_checked

def box12898_13_gram1 : Tree 12 := .split 0 0x0 7 8 (117210918677219) box12898_13_gram2 box12898_13_gram37
private theorem box12898_13_gram1_checked : box12898_13_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_13_gram1_run box12898_13_gram1_left_eq box12898_13_gram1_right_eq box12898_13_gram2_checked box12898_13_gram37_checked

def box12898_13_gram0 : Tree 12 := .split 12 0x21306032326060323260a9426032b29564a3a2637263a063 6 7 (118321138968950) box12898_13_gram1 box12898_13_gram100
private theorem box12898_13_gram0_checked : box12898_13_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_13_start = true :=
  Tree.checkToFrom_split_eq box12898_13_gram0_run box12898_13_gram0_left_eq box12898_13_gram0_right_eq box12898_13_gram1_checked box12898_13_gram100_checked

def box12898_13 : CoherenceTree 12 := .box box12898_13_gram0

theorem box12898_13_checked : box12898_13.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12898_13_gram0)
    box12898_13_start_eq box12898_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
