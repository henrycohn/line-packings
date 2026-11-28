module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.box27919_0_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.box27919_0_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.box27919_0_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.box27919_0_gram90

/-! # Gram checks for row 27919 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_0_gram25 : Tree 12 := .split 0 0x0 1 7 (-61246738316794) box27919_0_gram26 box27919_0_gram83
private theorem box27919_0_gram25_checked : box27919_0_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram25_run box27919_0_gram25_left_eq box27919_0_gram25_right_eq box27919_0_gram26_checked box27919_0_gram83_checked

def box27919_0_gram24 : Tree 12 := .split 0 0x0 3 7 (108883598559678) box27919_0_gram25 box27919_0_gram90
private theorem box27919_0_gram24_checked : box27919_0_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram24_run box27919_0_gram24_left_eq box27919_0_gram24_right_eq box27919_0_gram25_checked box27919_0_gram90_checked

def box27919_0_gram0 : Tree 12 := .split 4 0x92b5b15261525021 1 7 (-108883598559678) box27919_0_gram1 box27919_0_gram24
private theorem box27919_0_gram0_checked : box27919_0_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_start = true :=
  Tree.checkToFrom_split_eq box27919_0_gram0_run box27919_0_gram0_left_eq box27919_0_gram0_right_eq box27919_0_gram1_checked box27919_0_gram24_checked

def box27919_0 : CoherenceTree 12 := .box box27919_0_gram0

theorem box27919_0_checked : box27919_0.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27919_0_gram0)
    box27919_0_start_eq box27919_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
