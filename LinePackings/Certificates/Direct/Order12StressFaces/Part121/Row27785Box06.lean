module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.box27785_6_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.box27785_6_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.box27785_6_gram42

/-! # Gram checks for row 27785 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_6_gram10 : Tree 12 := .split 0 0x0 3 4 (125662517885304) box27785_6_gram11 box27785_6_gram42
private theorem box27785_6_gram10_checked : box27785_6_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram10_run box27785_6_gram10_left_eq box27785_6_gram10_right_eq box27785_6_gram11_checked box27785_6_gram42_checked

def box27785_6_gram0 : Tree 12 := .split 10 0xb27676b221303210b27676b28271439021303210 4 8 (-107395436881749) box27785_6_gram1 box27785_6_gram10
private theorem box27785_6_gram0_checked : box27785_6_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_start = true :=
  Tree.checkToFrom_split_eq box27785_6_gram0_run box27785_6_gram0_left_eq box27785_6_gram0_right_eq box27785_6_gram1_checked box27785_6_gram10_checked

def box27785_6 : CoherenceTree 12 := .box box27785_6_gram0

theorem box27785_6_checked : box27785_6.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27785_6_gram0)
    box27785_6_start_eq box27785_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
