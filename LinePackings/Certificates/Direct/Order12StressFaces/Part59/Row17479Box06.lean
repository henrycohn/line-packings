module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box06.box17479_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box06.box17479_6_gram14

/-! # Gram checks for row 17479 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box17479_6_gram0 : Tree 12 := .split 3 0x2130a8753280 1 5 (115447380884958) box17479_6_gram1 box17479_6_gram14
private theorem box17479_6_gram0_checked : box17479_6_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_6_start = true :=
  Tree.checkToFrom_split_eq box17479_6_gram0_run box17479_6_gram0_left_eq box17479_6_gram0_right_eq box17479_6_gram1_checked box17479_6_gram14_checked

def box17479_6 : CoherenceTree 12 := .box box17479_6_gram0

theorem box17479_6_checked : box17479_6.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17479_6_gram0)
    box17479_6_start_eq box17479_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
