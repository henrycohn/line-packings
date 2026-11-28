module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11.box27516_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11.box27516_11_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box11.box27516_11_gram58

/-! # Gram checks for row 27516 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_11_gram20 : Tree 12 := .split 0 0x0 1 9 (129474129431759) box27516_11_gram21 box27516_11_gram58
private theorem box27516_11_gram20_checked : box27516_11_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_11_gram20_run box27516_11_gram20_left_eq box27516_11_gram20_right_eq box27516_11_gram21_checked box27516_11_gram58_checked

def box27516_11_gram0 : Tree 12 := .split 2 0x9184ba53 5 9 (-104672522629726) box27516_11_gram1 box27516_11_gram20
private theorem box27516_11_gram0_checked : box27516_11_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_11_start = true :=
  Tree.checkToFrom_split_eq box27516_11_gram0_run box27516_11_gram0_left_eq box27516_11_gram0_right_eq box27516_11_gram1_checked box27516_11_gram20_checked

def box27516_11 : CoherenceTree 12 := .box box27516_11_gram0

theorem box27516_11_checked : box27516_11.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27516_11_gram0)
    box27516_11_start_eq box27516_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
