module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.box12269_13_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.box12269_13_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box13.box12269_13_gram72

/-! # Gram checks for row 12269 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12269_13_gram1 : Tree 12 := .split 0 0x0 2 3 (91611540871397) box12269_13_gram2 box12269_13_gram47
private theorem box12269_13_gram1_checked : box12269_13_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_13_gram1_run box12269_13_gram1_left_eq box12269_13_gram1_right_eq box12269_13_gram2_checked box12269_13_gram47_checked

def box12269_13_gram0 : Tree 12 := .split 4 0x82b5b285321082b5 3 6 (118321138968950) box12269_13_gram1 box12269_13_gram72
private theorem box12269_13_gram0_checked : box12269_13_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_13_start = true :=
  Tree.checkToFrom_split_eq box12269_13_gram0_run box12269_13_gram0_left_eq box12269_13_gram0_right_eq box12269_13_gram1_checked box12269_13_gram72_checked

def box12269_13 : CoherenceTree 12 := .box box12269_13_gram0

theorem box12269_13_checked : box12269_13.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12269_13_gram0)
    box12269_13_start_eq box12269_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
