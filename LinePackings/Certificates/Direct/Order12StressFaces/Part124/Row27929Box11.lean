module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box11.box27929_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box11.box27929_11_gram42

/-! # Gram checks for row 27929 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27929_11_gram0 : Tree 12 := .split 4 0xa784a18475637092 3 7 (119621583717204) box27929_11_gram1 box27929_11_gram42
private theorem box27929_11_gram0_checked : box27929_11_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_11_start = true :=
  Tree.checkToFrom_split_eq box27929_11_gram0_run box27929_11_gram0_left_eq box27929_11_gram0_right_eq box27929_11_gram1_checked box27929_11_gram42_checked

def box27929_11 : CoherenceTree 12 := .box box27929_11_gram0

theorem box27929_11_checked : box27929_11.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27929_11_gram0)
    box27929_11_start_eq box27929_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
