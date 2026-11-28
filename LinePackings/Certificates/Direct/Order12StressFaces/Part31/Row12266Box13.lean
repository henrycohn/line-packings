module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13.box12266_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13.box12266_13_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13.box12266_13_gram84

/-! # Gram checks for row 12266 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12266_13_gram1 : Tree 12 := .split 1 0x7431 4 6 (-118321138968951) box12266_13_gram2 box12266_13_gram69
private theorem box12266_13_gram1_checked : box12266_13_gram1.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram1_run box12266_13_gram1_left_eq box12266_13_gram1_right_eq box12266_13_gram2_checked box12266_13_gram69_checked

def box12266_13_gram0 : Tree 12 := .split 8 0x2130321021303210213032106397a7b2 3 4 (118321138968950) box12266_13_gram1 box12266_13_gram84
private theorem box12266_13_gram0_checked : box12266_13_gram0.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_start = true :=
  Tree.checkToFrom_split_eq box12266_13_gram0_run box12266_13_gram0_left_eq box12266_13_gram0_right_eq box12266_13_gram1_checked box12266_13_gram84_checked

def box12266_13 : CoherenceTree 12 := .box box12266_13_gram0

theorem box12266_13_checked : box12266_13.withAngles row12266Pattern row12266Orientation.signs row12266Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12266Pattern) (s := row12266Orientation.signs) (cuts := row12266Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12266_13_gram0)
    box12266_13_start_eq box12266_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
