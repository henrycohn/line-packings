module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.box27516_4_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.box27516_4_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box04.box27516_4_gram54

/-! # Gram checks for row 27516 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_4_gram20 : Tree 12 := .split 0 0x0 1 9 (126825762067798) box27516_4_gram21 box27516_4_gram54
private theorem box27516_4_gram20_checked : box27516_4_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_4_gram20_run box27516_4_gram20_left_eq box27516_4_gram20_right_eq box27516_4_gram21_checked box27516_4_gram54_checked

def box27516_4_gram0 : Tree 12 := .split 2 0x9184b093 5 9 (-103534397539113) box27516_4_gram1 box27516_4_gram20
private theorem box27516_4_gram0_checked : box27516_4_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_4_start = true :=
  Tree.checkToFrom_split_eq box27516_4_gram0_run box27516_4_gram0_left_eq box27516_4_gram0_right_eq box27516_4_gram1_checked box27516_4_gram20_checked

def box27516_4 : CoherenceTree 12 := .box box27516_4_gram0

theorem box27516_4_checked : box27516_4.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27516_4_gram0)
    box27516_4_start_eq box27516_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
