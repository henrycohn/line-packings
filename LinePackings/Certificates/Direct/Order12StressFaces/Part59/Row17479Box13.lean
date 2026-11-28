module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.box17479_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.box17479_13_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.box17479_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box13.box17479_13_gram26

/-! # Gram checks for row 17479 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17479_13_gram2 : Tree 12 := .split 1 0xa052 1 5 (76002818065444) box17479_13_gram3 box17479_13_gram4
private theorem box17479_13_gram2_checked : box17479_13_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_13_gram2_run box17479_13_gram2_left_eq box17479_13_gram2_right_eq box17479_13_gram3_checked box17479_13_gram4_checked

def box17479_13_gram1 : Tree 12 := .split 1 0xa154 0 5 (115808682528918) box17479_13_gram2 box17479_13_gram17
private theorem box17479_13_gram1_checked : box17479_13_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_13_gram1_run box17479_13_gram1_left_eq box17479_13_gram1_right_eq box17479_13_gram2_checked box17479_13_gram17_checked

def box17479_13_gram0 : Tree 12 := .split 2 0x40314253 1 5 (120321873988820) box17479_13_gram1 box17479_13_gram26
private theorem box17479_13_gram0_checked : box17479_13_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_13_start = true :=
  Tree.checkToFrom_split_eq box17479_13_gram0_run box17479_13_gram0_left_eq box17479_13_gram0_right_eq box17479_13_gram1_checked box17479_13_gram26_checked

def box17479_13 : CoherenceTree 12 := .box box17479_13_gram0

theorem box17479_13_checked : box17479_13.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17479_13_gram0)
    box17479_13_start_eq box17479_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
