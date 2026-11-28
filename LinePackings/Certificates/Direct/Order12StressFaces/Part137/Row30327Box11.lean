module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.box30327_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.box30327_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.box30327_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.box30327_11_gram42

/-! # Gram checks for row 30327 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30327_11_gram22 : Tree 12 := .split 0 0x0 0 5 (162539828117554) box30327_11_gram23 box30327_11_gram42
private theorem box30327_11_gram22_checked : box30327_11_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram22_run box30327_11_gram22_left_eq box30327_11_gram22_right_eq box30327_11_gram23_checked box30327_11_gram42_checked

def box30327_11_gram12 : Tree 12 := .split 1 0x4051 0 8 (116858542213402) box30327_11_gram13 box30327_11_gram22
private theorem box30327_11_gram12_checked : box30327_11_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram12_run box30327_11_gram12_left_eq box30327_11_gram12_right_eq box30327_11_gram13_checked box30327_11_gram22_checked

def box30327_11_gram0 : Tree 12 := .split 9 0x218553b8a3b781b582a542a5a18571a465a2 0 5 (116858542213402) box30327_11_gram1 box30327_11_gram12
private theorem box30327_11_gram0_checked : box30327_11_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_start = true :=
  Tree.checkToFrom_split_eq box30327_11_gram0_run box30327_11_gram0_left_eq box30327_11_gram0_right_eq box30327_11_gram1_checked box30327_11_gram12_checked

def box30327_11 : CoherenceTree 12 := .box box30327_11_gram0

theorem box30327_11_checked : box30327_11.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30327_11_gram0)
    box30327_11_start_eq box30327_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
