module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.box30373_11_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.box30373_11_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.box30373_11_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.box30373_11_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.box30373_11_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box11.box30373_11_gram68

/-! # Gram checks for row 30373 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30373_11_gram43 : Tree 12 := .split 1 0x2150 0 9 (187696677886607) box30373_11_gram44 box30373_11_gram51
private theorem box30373_11_gram43_checked : box30373_11_gram43.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box30373_11_gram43_run box30373_11_gram43_left_eq box30373_11_gram43_right_eq box30373_11_gram44_checked box30373_11_gram51_checked

def box30373_11_gram42 : Tree 12 := .split 0 0x0 0 5 (136948164337796) box30373_11_gram43 box30373_11_gram68
private theorem box30373_11_gram42_checked : box30373_11_gram42.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram42_run box30373_11_gram42_left_eq box30373_11_gram42_right_eq box30373_11_gram43_checked box30373_11_gram68_checked

def box30373_11_gram32 : Tree 12 := .split 1 0x7053 0 9 (167172241751508) box30373_11_gram33 box30373_11_gram42
private theorem box30373_11_gram32_checked : box30373_11_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram32_run box30373_11_gram32_left_eq box30373_11_gram32_right_eq box30373_11_gram33_checked box30373_11_gram42_checked

def box30373_11_gram12 : Tree 12 := .split 0 0x0 0 5 (103237246826086) box30373_11_gram13 box30373_11_gram32
private theorem box30373_11_gram12_checked : box30373_11_gram12.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30373_11_gram12_run box30373_11_gram12_left_eq box30373_11_gram12_right_eq box30373_11_gram13_checked box30373_11_gram32_checked

def box30373_11_gram0 : Tree 12 := .split 4 0x95739273a372a072 0 9 (126123369481310) box30373_11_gram1 box30373_11_gram12
private theorem box30373_11_gram0_checked : box30373_11_gram0.checkToFrom row30373Orientation.signs (fun _ => false) box30373_11_start = true :=
  Tree.checkToFrom_split_eq box30373_11_gram0_run box30373_11_gram0_left_eq box30373_11_gram0_right_eq box30373_11_gram1_checked box30373_11_gram12_checked

def box30373_11 : CoherenceTree 12 := .box box30373_11_gram0

theorem box30373_11_checked : box30373_11.withAngles row30373Pattern row30373Orientation.signs row30373Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30373Pattern) (s := row30373Orientation.signs) (cuts := row30373Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30373_11_gram0)
    box30373_11_start_eq box30373_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
