module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.box27924_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.box27924_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.box27924_11_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.box27924_11_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.box27924_11_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box11.box27924_11_gram68

/-! # Gram checks for row 27924 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27924_11_gram17 : Tree 12 := .split 0 0x0 1 7 (-91167507927412) box27924_11_gram18 box27924_11_gram29
private theorem box27924_11_gram17_checked : box27924_11_gram17.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram17_run box27924_11_gram17_left_eq box27924_11_gram17_right_eq box27924_11_gram18_checked box27924_11_gram29_checked

def box27924_11_gram16 : Tree 12 := .split 1 0x8271 3 7 (63119136277114) box27924_11_gram17 box27924_11_gram44
private theorem box27924_11_gram16_checked : box27924_11_gram16.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram16_run box27924_11_gram16_left_eq box27924_11_gram16_right_eq box27924_11_gram17_checked box27924_11_gram44_checked

def box27924_11_gram15 : Tree 12 := .split 0 0x0 1 7 (-69276995419974) box27924_11_gram16 box27924_11_gram67
private theorem box27924_11_gram15_checked : box27924_11_gram15.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27924_11_gram15_run box27924_11_gram15_left_eq box27924_11_gram15_right_eq box27924_11_gram16_checked box27924_11_gram67_checked

def box27924_11_gram14 : Tree 12 := .split 0 0x0 3 7 (100742302149130) box27924_11_gram15 box27924_11_gram68
private theorem box27924_11_gram14_checked : box27924_11_gram14.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27924_11_gram14_run box27924_11_gram14_left_eq box27924_11_gram14_right_eq box27924_11_gram15_checked box27924_11_gram68_checked

def box27924_11_gram0 : Tree 12 := .split 3 0x7398a184b093 1 7 (-113058020434849) box27924_11_gram1 box27924_11_gram14
private theorem box27924_11_gram0_checked : box27924_11_gram0.checkToFrom row27924Orientation.signs (fun _ => false) box27924_11_start = true :=
  Tree.checkToFrom_split_eq box27924_11_gram0_run box27924_11_gram0_left_eq box27924_11_gram0_right_eq box27924_11_gram1_checked box27924_11_gram14_checked

def box27924_11 : CoherenceTree 12 := .box box27924_11_gram0

theorem box27924_11_checked : box27924_11.withAngles row27924Pattern row27924Orientation.signs row27924Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27924Pattern) (s := row27924Orientation.signs) (cuts := row27924Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27924_11_gram0)
    box27924_11_start_eq box27924_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
