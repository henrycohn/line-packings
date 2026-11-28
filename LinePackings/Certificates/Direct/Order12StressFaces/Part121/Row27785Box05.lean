module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.box27785_5_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.box27785_5_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.box27785_5_gram38

/-! # Gram checks for row 27785 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27785_5_gram10 : Tree 12 := .split 0 0x0 3 4 (125253412774622) box27785_5_gram11 box27785_5_gram38
private theorem box27785_5_gram10_checked : box27785_5_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram10_run box27785_5_gram10_left_eq box27785_5_gram10_right_eq box27785_5_gram11_checked box27785_5_gram38_checked

def box27785_5_gram0 : Tree 12 := .split 10 0xb27676b23210b27676b221303210827143902130 4 8 (-107125829417391) box27785_5_gram1 box27785_5_gram10
private theorem box27785_5_gram0_checked : box27785_5_gram0.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_start = true :=
  Tree.checkToFrom_split_eq box27785_5_gram0_run box27785_5_gram0_left_eq box27785_5_gram0_right_eq box27785_5_gram1_checked box27785_5_gram10_checked

def box27785_5 : CoherenceTree 12 := .box box27785_5_gram0

theorem box27785_5_checked : box27785_5.withAngles row27785Pattern row27785Orientation.signs row27785Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27785Pattern) (s := row27785Orientation.signs) (cuts := row27785Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27785_5_gram0)
    box27785_5_start_eq box27785_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
