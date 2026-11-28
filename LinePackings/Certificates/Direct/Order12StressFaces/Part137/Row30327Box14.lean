module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.box30327_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.box30327_14_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.box30327_14_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.box30327_14_gram56

/-! # Gram checks for row 30327 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30327_14_gram28 : Tree 12 := .split 0 0x0 0 5 (164191656871557) box30327_14_gram29 box30327_14_gram56
private theorem box30327_14_gram28_checked : box30327_14_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram28_run box30327_14_gram28_left_eq box30327_14_gram28_right_eq box30327_14_gram29_checked box30327_14_gram56_checked

def box30327_14_gram16 : Tree 12 := .split 1 0x4051 0 8 (119053892000608) box30327_14_gram17 box30327_14_gram28
private theorem box30327_14_gram16_checked : box30327_14_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram16_run box30327_14_gram16_left_eq box30327_14_gram16_right_eq box30327_14_gram17_checked box30327_14_gram28_checked

def box30327_14_gram0 : Tree 12 := .split 7 0x218554a153b881b582a542a587b3 0 5 (119053892000608) box30327_14_gram1 box30327_14_gram16
private theorem box30327_14_gram0_checked : box30327_14_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_start = true :=
  Tree.checkToFrom_split_eq box30327_14_gram0_run box30327_14_gram0_left_eq box30327_14_gram0_right_eq box30327_14_gram1_checked box30327_14_gram16_checked

def box30327_14 : CoherenceTree 12 := .box box30327_14_gram0

theorem box30327_14_checked : box30327_14.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30327_14_gram0)
    box30327_14_start_eq box30327_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
