module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.box27516_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.box27516_14_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.box27516_14_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.box27516_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box14.box27516_14_gram58

/-! # Gram checks for row 27516 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27516_14_gram20 : Tree 12 := .split 0 0x0 1 9 (93251511405726) box27516_14_gram21 box27516_14_gram32
private theorem box27516_14_gram20_checked : box27516_14_gram20.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram20_run box27516_14_gram20_left_eq box27516_14_gram20_right_eq box27516_14_gram21_checked box27516_14_gram32_checked

def box27516_14_gram19 : Tree 12 := .split 0 0x0 5 9 (-66839662210110) box27516_14_gram20 box27516_14_gram49
private theorem box27516_14_gram19_checked : box27516_14_gram19.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27516_14_gram19_run box27516_14_gram19_left_eq box27516_14_gram19_right_eq box27516_14_gram20_checked box27516_14_gram49_checked

def box27516_14_gram18 : Tree 12 := .split 0 0x0 1 9 (129428356423446) box27516_14_gram19 box27516_14_gram58
private theorem box27516_14_gram18_checked : box27516_14_gram18.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27516_14_gram18_run box27516_14_gram18_left_eq box27516_14_gram18_right_eq box27516_14_gram19_checked box27516_14_gram58_checked

def box27516_14_gram0 : Tree 12 := .split 4 0x9184ba53b2615061 5 9 (-104900962161510) box27516_14_gram1 box27516_14_gram18
private theorem box27516_14_gram0_checked : box27516_14_gram0.checkToFrom row27516Orientation.signs (fun _ => false) box27516_14_start = true :=
  Tree.checkToFrom_split_eq box27516_14_gram0_run box27516_14_gram0_left_eq box27516_14_gram0_right_eq box27516_14_gram1_checked box27516_14_gram18_checked

def box27516_14 : CoherenceTree 12 := .box box27516_14_gram0

theorem box27516_14_checked : box27516_14.withAngles row27516Pattern row27516Orientation.signs row27516Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27516Pattern) (s := row27516Orientation.signs) (cuts := row27516Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27516_14_gram0)
    box27516_14_start_eq box27516_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
