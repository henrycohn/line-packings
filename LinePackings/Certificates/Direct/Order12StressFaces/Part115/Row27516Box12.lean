module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12.box27516_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12.box27516_12_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box12.box27516_12_gram52

/-! # Gram checks for row 27516 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_12_gram14 : Tree 12 := .split 0 0x0 1 9 (129464795569416) box27516_12_gram15 box27516_12_gram52
private theorem box27516_12_gram14_checked : box27516_12_gram14.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_12_gram14_run box27516_12_gram14_left_eq box27516_12_gram14_right_eq box27516_12_gram15_checked box27516_12_gram52_checked

def box27516_12_gram0 : Tree 12 := .split 4 0x9184ba539153b261 5 9 (-104770323429332) box27516_12_gram1 box27516_12_gram14
private theorem box27516_12_gram0_checked : box27516_12_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_12_start = true :=
  Tree.checkToFrom_split_eq box27516_12_gram0_run box27516_12_gram0_left_eq box27516_12_gram0_right_eq box27516_12_gram1_checked box27516_12_gram14_checked

def box27516_12 : CoherenceTree 12 := .box box27516_12_gram0

theorem box27516_12_checked : box27516_12.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27516_12_gram0)
    box27516_12_start_eq box27516_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
