module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram22
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram46
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram84
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram143
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.box27919_9_gram144

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_9_gram45 : Tree 12 := .split 1 0x9783 1 7 (-91983619744444) box27919_9_gram46 box27919_9_gram57
private theorem box27919_9_gram45_checked : box27919_9_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram45_run box27919_9_gram45_left_eq box27919_9_gram45_right_eq box27919_9_gram46_checked box27919_9_gram57_checked

def box27919_9_gram21 : Tree 12 := .split 1 0x5471 3 7 (46338011280154) box27919_9_gram22 box27919_9_gram45
private theorem box27919_9_gram21_checked : box27919_9_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram21_run box27919_9_gram21_left_eq box27919_9_gram21_right_eq box27919_9_gram22_checked box27919_9_gram45_checked

def box27919_9_gram20 : Tree 12 := .split 0 0x0 1 7 (-69094882116934) box27919_9_gram21 box27919_9_gram84
private theorem box27919_9_gram20_checked : box27919_9_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram20_run box27919_9_gram20_left_eq box27919_9_gram20_right_eq box27919_9_gram21_checked box27919_9_gram84_checked

def box27919_9_gram87 : Tree 12 := .split 1 0xb095 1 7 (-91983619744444) box27919_9_gram88 box27919_9_gram103
private theorem box27919_9_gram87_checked : box27919_9_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram86_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram87_run box27919_9_gram87_left_eq box27919_9_gram87_right_eq box27919_9_gram88_checked box27919_9_gram103_checked

def box27919_9_gram86 : Tree 12 := .split 1 0x8271 3 7 (92379220116636) box27919_9_gram87 box27919_9_gram134
private theorem box27919_9_gram86_checked : box27919_9_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram85_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram86_run box27919_9_gram86_left_eq box27919_9_gram86_right_eq box27919_9_gram87_checked box27919_9_gram134_checked

def box27919_9_gram85 : Tree 12 := .split 0 0x0 1 7 (-69094882116934) box27919_9_gram86 box27919_9_gram143
private theorem box27919_9_gram85_checked : box27919_9_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram85_run box27919_9_gram85_left_eq box27919_9_gram85_right_eq box27919_9_gram86_checked box27919_9_gram143_checked

def box27919_9_gram19 : Tree 12 := .split 0 0x0 3 7 (69358615698395) box27919_9_gram20 box27919_9_gram85
private theorem box27919_9_gram19_checked : box27919_9_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram19_run box27919_9_gram19_left_eq box27919_9_gram19_right_eq box27919_9_gram20_checked box27919_9_gram85_checked

def box27919_9_gram1 : Tree 12 := .split 0 0x0 1 7 (-114872357371954) box27919_9_gram2 box27919_9_gram19
private theorem box27919_9_gram1_checked : box27919_9_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram1_run box27919_9_gram1_left_eq box27919_9_gram1_right_eq box27919_9_gram2_checked box27919_9_gram19_checked

def box27919_9_gram0 : Tree 12 := .split 2 0x92b5b152 3 7 (115399824534877) box27919_9_gram1 box27919_9_gram144
private theorem box27919_9_gram0_checked : box27919_9_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_start = true :=
  Tree.checkToFrom_split_eq box27919_9_gram0_run box27919_9_gram0_left_eq box27919_9_gram0_right_eq box27919_9_gram1_checked box27919_9_gram144_checked

def box27919_9 : CoherenceTree 12 := .box box27919_9_gram0

theorem box27919_9_checked : box27919_9.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27919_9_gram0)
    box27919_9_start_eq box27919_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
