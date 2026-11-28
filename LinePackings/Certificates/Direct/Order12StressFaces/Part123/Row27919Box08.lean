module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.box27919_8_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.box27919_8_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.box27919_8_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.box27919_8_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.box27919_8_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.box27919_8_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.box27919_8_gram144

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27919_8_gram23 : Tree 12 := .split 1 0x9783 1 7 (-91561698861648) box27919_8_gram24 box27919_8_gram43
private theorem box27919_8_gram23_checked : box27919_8_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram23_run box27919_8_gram23_left_eq box27919_8_gram23_right_eq box27919_8_gram24_checked box27919_8_gram43_checked

def box27919_8_gram78 : Tree 12 := .split 0 0x0 1 7 (-91561698861648) box27919_8_gram79 box27919_8_gram96
private theorem box27919_8_gram78_checked : box27919_8_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram78_run box27919_8_gram78_left_eq box27919_8_gram78_right_eq box27919_8_gram79_checked box27919_8_gram96_checked

def box27919_8_gram22 : Tree 12 := .split 1 0x8271 3 7 (68451477373796) box27919_8_gram23 box27919_8_gram78
private theorem box27919_8_gram22_checked : box27919_8_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram22_run box27919_8_gram22_left_eq box27919_8_gram22_right_eq box27919_8_gram23_checked box27919_8_gram78_checked

def box27919_8_gram21 : Tree 12 := .split 0 0x0 1 7 (-68451477373796) box27919_8_gram22 box27919_8_gram133
private theorem box27919_8_gram21_checked : box27919_8_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram21_run box27919_8_gram21_left_eq box27919_8_gram21_right_eq box27919_8_gram22_checked box27919_8_gram133_checked

def box27919_8_gram20 : Tree 12 := .split 0 0x0 3 7 (114671920349500) box27919_8_gram21 box27919_8_gram144
private theorem box27919_8_gram20_checked : box27919_8_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram20_run box27919_8_gram20_left_eq box27919_8_gram20_right_eq box27919_8_gram21_checked box27919_8_gram144_checked

def box27919_8_gram0 : Tree 12 := .split 3 0x92b5b095b152 1 7 (-114671920349500) box27919_8_gram1 box27919_8_gram20
private theorem box27919_8_gram0_checked : box27919_8_gram0.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_start = true :=
  Tree.checkToFrom_split_eq box27919_8_gram0_run box27919_8_gram0_left_eq box27919_8_gram0_right_eq box27919_8_gram1_checked box27919_8_gram20_checked

def box27919_8 : CoherenceTree 12 := .box box27919_8_gram0

theorem box27919_8_checked : box27919_8.withAngles row27919Pattern row27919Orientation.signs row27919Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27919Pattern) (s := row27919Orientation.signs) (cuts := row27919Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27919_8_gram0)
    box27919_8_start_eq box27919_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
