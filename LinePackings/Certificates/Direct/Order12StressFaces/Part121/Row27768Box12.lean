module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram11
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.box27768_12_gram98

/-! # Gram checks for row 27768 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_12_gram20 : Tree 12 := .split 1 0x3210 0 5 (97379342164345) box27768_12_gram21 box27768_12_gram32
private theorem box27768_12_gram20_checked : box27768_12_gram20.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram20_run box27768_12_gram20_left_eq box27768_12_gram20_right_eq box27768_12_gram21_checked box27768_12_gram32_checked

def box27768_12_gram10 : Tree 12 := .split 0 0x0 1 2 (58688933045736) box27768_12_gram11 box27768_12_gram20
private theorem box27768_12_gram10_checked : box27768_12_gram10.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram10_run box27768_12_gram10_left_eq box27768_12_gram10_right_eq box27768_12_gram11_checked box27768_12_gram20_checked

def box27768_12_gram2 : Tree 12 := .split 0 0x0 0 5 (75137100611486) box27768_12_gram3 box27768_12_gram10
private theorem box27768_12_gram2_checked : box27768_12_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram2_run box27768_12_gram2_left_eq box27768_12_gram2_right_eq box27768_12_gram3_checked box27768_12_gram10_checked

def box27768_12_gram1 : Tree 12 := .split 0 0x0 1 2 (90789704607014) box27768_12_gram2 box27768_12_gram45
private theorem box27768_12_gram1_checked : box27768_12_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram1_run box27768_12_gram1_left_eq box27768_12_gram1_right_eq box27768_12_gram2_checked box27768_12_gram45_checked

def box27768_12_gram60 : Tree 12 := .split 2 0x43904051 1 2 (58688933045736) box27768_12_gram61 box27768_12_gram78
private theorem box27768_12_gram60_checked : box27768_12_gram60.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram60_run box27768_12_gram60_left_eq box27768_12_gram60_right_eq box27768_12_gram61_checked box27768_12_gram78_checked

def box27768_12_gram59 : Tree 12 := .split 0 0x0 0 5 (164106066822922) box27768_12_gram60 box27768_12_gram93
private theorem box27768_12_gram59_checked : box27768_12_gram59.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram59_run box27768_12_gram59_left_eq box27768_12_gram59_right_eq box27768_12_gram60_checked box27768_12_gram93_checked

def box27768_12_gram58 : Tree 12 := .split 0 0x0 1 2 (90789704607014) box27768_12_gram59 box27768_12_gram98
private theorem box27768_12_gram58_checked : box27768_12_gram58.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram58_run box27768_12_gram58_left_eq box27768_12_gram58_right_eq box27768_12_gram59_checked box27768_12_gram98_checked

def box27768_12_gram0 : Tree 12 := .split 4 0x2130b264926475a1 0 5 (119621583717204) box27768_12_gram1 box27768_12_gram58
private theorem box27768_12_gram0_checked : box27768_12_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_start = true :=
  Tree.checkToFrom_split_eq box27768_12_gram0_run box27768_12_gram0_left_eq box27768_12_gram0_right_eq box27768_12_gram1_checked box27768_12_gram58_checked

def box27768_12 : CoherenceTree 12 := .box box27768_12_gram0

theorem box27768_12_checked : box27768_12.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27768_12_gram0)
    box27768_12_start_eq box27768_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
