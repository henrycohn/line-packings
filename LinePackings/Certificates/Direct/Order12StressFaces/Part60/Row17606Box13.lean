module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.box17606_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.box17606_13_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.box17606_13_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.box17606_13_gram38

/-! # Gram checks for row 17606 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17606_13_gram22 : Tree 12 := .split 0 0x0 0 5 (164640929912196) box17606_13_gram23 box17606_13_gram38
private theorem box17606_13_gram22_checked : box17606_13_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram22_run box17606_13_gram22_left_eq box17606_13_gram22_right_eq box17606_13_gram23_checked box17606_13_gram38_checked

def box17606_13_gram16 : Tree 12 := .split 0 0x0 1 5 (120321873988820) box17606_13_gram17 box17606_13_gram22
private theorem box17606_13_gram16_checked : box17606_13_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram16_run box17606_13_gram16_left_eq box17606_13_gram16_right_eq box17606_13_gram17_checked box17606_13_gram22_checked

def box17606_13_gram0 : Tree 12 := .split 0 0x0 0 5 (120321873988820) box17606_13_gram1 box17606_13_gram16
private theorem box17606_13_gram0_checked : box17606_13_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_start = true :=
  Tree.checkToFrom_split_eq box17606_13_gram0_run box17606_13_gram0_left_eq box17606_13_gram0_right_eq box17606_13_gram1_checked box17606_13_gram16_checked

def box17606_13 : CoherenceTree 12 := .box box17606_13_gram0

theorem box17606_13_checked : box17606_13.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17606_13_gram0)
    box17606_13_start_eq box17606_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
