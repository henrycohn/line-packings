module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.box17606_9_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.box17606_9_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.box17606_9_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box09.box17606_9_gram26

/-! # Gram checks for row 17606 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17606_9_gram16 : Tree 12 := .split 0 0x0 0 5 (162505405643904) box17606_9_gram17 box17606_9_gram26
private theorem box17606_9_gram16_checked : box17606_9_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box17606_9_gram16_run box17606_9_gram16_left_eq box17606_9_gram16_right_eq box17606_9_gram17_checked box17606_9_gram26_checked

def box17606_9_gram10 : Tree 12 := .split 0 0x0 1 5 (117528569079968) box17606_9_gram11 box17606_9_gram16
private theorem box17606_9_gram10_checked : box17606_9_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_9_gram10_run box17606_9_gram10_left_eq box17606_9_gram10_right_eq box17606_9_gram11_checked box17606_9_gram16_checked

def box17606_9_gram0 : Tree 12 := .split 0 0x0 0 5 (117528569079968) box17606_9_gram1 box17606_9_gram10
private theorem box17606_9_gram0_checked : box17606_9_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_9_start = true :=
  Tree.checkToFrom_split_eq box17606_9_gram0_run box17606_9_gram0_left_eq box17606_9_gram0_right_eq box17606_9_gram1_checked box17606_9_gram10_checked

def box17606_9 : CoherenceTree 12 := .box box17606_9_gram0

theorem box17606_9_checked : box17606_9.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17606_9_gram0)
    box17606_9_start_eq box17606_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
