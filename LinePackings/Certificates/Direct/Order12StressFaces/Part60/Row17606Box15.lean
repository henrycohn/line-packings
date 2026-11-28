module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.box17606_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.box17606_15_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.box17606_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.box17606_15_gram48

/-! # Gram checks for row 17606 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17606_15_gram24 : Tree 12 := .split 0 0x0 0 5 (165712614131302) box17606_15_gram25 box17606_15_gram48
private theorem box17606_15_gram24_checked : box17606_15_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram24_run box17606_15_gram24_left_eq box17606_15_gram24_right_eq box17606_15_gram25_checked box17606_15_gram48_checked

def box17606_15_gram16 : Tree 12 := .split 0 0x0 1 5 (121726370613165) box17606_15_gram17 box17606_15_gram24
private theorem box17606_15_gram16_checked : box17606_15_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram16_run box17606_15_gram16_left_eq box17606_15_gram16_right_eq box17606_15_gram17_checked box17606_15_gram24_checked

def box17606_15_gram0 : Tree 12 := .split 0 0x0 0 5 (121726370613165) box17606_15_gram1 box17606_15_gram16
private theorem box17606_15_gram0_checked : box17606_15_gram0.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_start = true :=
  Tree.checkToFrom_split_eq box17606_15_gram0_run box17606_15_gram0_left_eq box17606_15_gram0_right_eq box17606_15_gram1_checked box17606_15_gram16_checked

def box17606_15 : CoherenceTree 12 := .box box17606_15_gram0

theorem box17606_15_checked : box17606_15.withAngles row17606Pattern row17606Orientation.signs row17606Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17606Pattern) (s := row17606Orientation.signs) (cuts := row17606Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17606_15_gram0)
    box17606_15_start_eq box17606_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
