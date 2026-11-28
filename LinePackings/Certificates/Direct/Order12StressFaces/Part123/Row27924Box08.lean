module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.box27924_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.box27924_8_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.box27924_8_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.box27924_8_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.box27924_8_gram54

/-! # Gram checks for row 27924 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_8_gram18 : Tree 12 := .split 1 0x8271 3 7 (60686629454510) box27924_8_gram19 box27924_8_gram38
private theorem box27924_8_gram18_checked : box27924_8_gram18.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram18_run box27924_8_gram18_left_eq box27924_8_gram18_right_eq box27924_8_gram19_checked box27924_8_gram38_checked

def box27924_8_gram17 : Tree 12 := .split 0 0x0 1 7 (-67921718699945) box27924_8_gram18 box27924_8_gram53
private theorem box27924_8_gram17_checked : box27924_8_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram17_run box27924_8_gram17_left_eq box27924_8_gram17_right_eq box27924_8_gram18_checked box27924_8_gram53_checked

def box27924_8_gram16 : Tree 12 := .split 0 0x0 3 7 (99142224510928) box27924_8_gram17 box27924_8_gram54
private theorem box27924_8_gram16_checked : box27924_8_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram16_run box27924_8_gram16_left_eq box27924_8_gram16_right_eq box27924_8_gram17_checked box27924_8_gram54_checked

def box27924_8_gram0 : Tree 12 := .split 3 0x7398a184b093 1 7 (-113612403001797) box27924_8_gram1 box27924_8_gram16
private theorem box27924_8_gram0_checked : box27924_8_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_start = true :=
  Tree.checkToFrom_split_eq box27924_8_gram0_run box27924_8_gram0_left_eq box27924_8_gram0_right_eq box27924_8_gram1_checked box27924_8_gram16_checked

def box27924_8 : CoherenceTree 12 := .box box27924_8_gram0

theorem box27924_8_checked : box27924_8.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27924_8_gram0)
    box27924_8_start_eq box27924_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
