module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12.box27641_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12.box27641_12_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Box12.box27641_12_gram40

/-! # Gram checks for row 27641 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27641_12_gram8 : Tree 12 := .split 0 0x0 1 9 (129464795569416) box27641_12_gram9 box27641_12_gram40
private theorem box27641_12_gram8_checked : box27641_12_gram8.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27641_12_gram8_run box27641_12_gram8_left_eq box27641_12_gram8_right_eq box27641_12_gram9_checked box27641_12_gram40_checked

def box27641_12_gram0 : Tree 12 := .split 3 0xa89791849153 5 9 (-104770323429332) box27641_12_gram1 box27641_12_gram8
private theorem box27641_12_gram0_checked : box27641_12_gram0.checkToFrom row27641Orientation.signs (fun _ => false) box27641_12_start = true :=
  Tree.checkToFrom_split_eq box27641_12_gram0_run box27641_12_gram0_left_eq box27641_12_gram0_right_eq box27641_12_gram1_checked box27641_12_gram8_checked

def box27641_12 : CoherenceTree 12 := .box box27641_12_gram0

theorem box27641_12_checked : box27641_12.withAngles row27641Pattern row27641Orientation.signs row27641Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27641Pattern) (s := row27641Orientation.signs) (cuts := row27641Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27641_12_gram0)
    box27641_12_start_eq box27641_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
