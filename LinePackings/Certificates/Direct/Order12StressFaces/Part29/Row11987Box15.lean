module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.box11987_15_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.box11987_15_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.box11987_15_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.box11987_15_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box15.box11987_15_gram56

/-! # Gram checks for row 11987 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box11987_15_gram12 : Tree 12 := .split 5 0x42102130407132707130 0 5 (71921929329129) box11987_15_gram13 box11987_15_gram18
private theorem box11987_15_gram12_checked : box11987_15_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_15_gram12_run box11987_15_gram12_left_eq box11987_15_gram12_right_eq box11987_15_gram13_checked box11987_15_gram18_checked

def box11987_15_gram2 : Tree 12 := .split 0 0x0 0 7 (76162240786803) box11987_15_gram3 box11987_15_gram12
private theorem box11987_15_gram2_checked : box11987_15_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram2_run box11987_15_gram2_left_eq box11987_15_gram2_right_eq box11987_15_gram3_checked box11987_15_gram12_checked

def box11987_15_gram1 : Tree 12 := .split 2 0x21304071 0 5 (113967486704656) box11987_15_gram2 box11987_15_gram41
private theorem box11987_15_gram1_checked : box11987_15_gram1.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11987_15_gram1_run box11987_15_gram1_left_eq box11987_15_gram1_right_eq box11987_15_gram2_checked box11987_15_gram41_checked

def box11987_15_gram0 : Tree 12 := .split 5 0x403153a8b8a5b0624371 0 7 (118570597996715) box11987_15_gram1 box11987_15_gram56
private theorem box11987_15_gram0_checked : box11987_15_gram0.checkToFrom row11987Orientation.signs (fun _ => false) box11987_15_start = true :=
  Tree.checkToFrom_split_eq box11987_15_gram0_run box11987_15_gram0_left_eq box11987_15_gram0_right_eq box11987_15_gram1_checked box11987_15_gram56_checked

def box11987_15 : CoherenceTree 12 := .box box11987_15_gram0

theorem box11987_15_checked : box11987_15.withAngles row11987Pattern row11987Orientation.signs row11987Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11987Pattern) (s := row11987Orientation.signs) (cuts := row11987Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11987_15_gram0)
    box11987_15_start_eq box11987_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
