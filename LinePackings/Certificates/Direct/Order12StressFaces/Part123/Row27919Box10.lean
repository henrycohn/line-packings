module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram67
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram155
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.box27919_10_gram156

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_10_gram49 : Tree 12 := .split 1 0x9783 1 7 (-92325316922573) box27919_10_gram50 box27919_10_gram67
private theorem box27919_10_gram49_checked : box27919_10_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram49_run box27919_10_gram49_left_eq box27919_10_gram49_right_eq box27919_10_gram50_checked box27919_10_gram67_checked

def box27919_10_gram19 : Tree 12 := .split 1 0x5471 3 7 (47336463770565) box27919_10_gram20 box27919_10_gram49
private theorem box27919_10_gram19_checked : box27919_10_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram19_run box27919_10_gram19_left_eq box27919_10_gram19_right_eq box27919_10_gram20_checked box27919_10_gram49_checked

def box27919_10_gram18 : Tree 12 := .split 0 0x0 1 7 (-69685450903132) box27919_10_gram19 box27919_10_gram98
private theorem box27919_10_gram18_checked : box27919_10_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram18_run box27919_10_gram18_left_eq box27919_10_gram18_right_eq box27919_10_gram19_checked box27919_10_gram98_checked

def box27919_10_gram101 : Tree 12 := .split 0 0x0 1 7 (-92325316922573) box27919_10_gram102 box27919_10_gram117
private theorem box27919_10_gram101_checked : box27919_10_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram100_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram101_run box27919_10_gram101_left_eq box27919_10_gram101_right_eq box27919_10_gram102_checked box27919_10_gram117_checked

def box27919_10_gram100 : Tree 12 := .split 1 0x8271 3 7 (93197953583196) box27919_10_gram101 box27919_10_gram146
private theorem box27919_10_gram100_checked : box27919_10_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram99_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram100_run box27919_10_gram100_left_eq box27919_10_gram100_right_eq box27919_10_gram101_checked box27919_10_gram146_checked

def box27919_10_gram99 : Tree 12 := .split 0 0x0 1 7 (-69685450903132) box27919_10_gram100 box27919_10_gram155
private theorem box27919_10_gram99_checked : box27919_10_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram99_run box27919_10_gram99_left_eq box27919_10_gram99_right_eq box27919_10_gram100_checked box27919_10_gram155_checked

def box27919_10_gram17 : Tree 12 := .split 0 0x0 3 7 (70267208676881) box27919_10_gram18 box27919_10_gram99
private theorem box27919_10_gram17_checked : box27919_10_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram17_run box27919_10_gram17_left_eq box27919_10_gram17_right_eq box27919_10_gram18_checked box27919_10_gram99_checked

def box27919_10_gram1 : Tree 12 := .split 0 0x0 1 7 (-114965182942013) box27919_10_gram2 box27919_10_gram17
private theorem box27919_10_gram1_checked : box27919_10_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram1_run box27919_10_gram1_left_eq box27919_10_gram1_right_eq box27919_10_gram2_checked box27919_10_gram17_checked

def box27919_10_gram0 : Tree 12 := .split 2 0x92b5b152 3 7 (116128698489512) box27919_10_gram1 box27919_10_gram156
private theorem box27919_10_gram0_checked : box27919_10_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_start = true :=
  Tree.checkToFrom_split_eq box27919_10_gram0_run box27919_10_gram0_left_eq box27919_10_gram0_right_eq box27919_10_gram1_checked box27919_10_gram156_checked

def box27919_10 : CoherenceTree 12 := .box box27919_10_gram0

theorem box27919_10_checked : box27919_10.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27919_10_gram0)
    box27919_10_start_eq box27919_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
