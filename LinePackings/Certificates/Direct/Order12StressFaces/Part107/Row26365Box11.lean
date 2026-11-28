module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.box26365_11_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.box26365_11_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.box26365_11_gram23
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.box26365_11_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.box26365_11_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.box26365_11_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.box26365_11_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box11.box26365_11_gram114

/-! # Gram checks for row 26365 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_11_gram5 : Tree 12 := .split 0 0x0 2 9 (-185380471069631) box26365_11_gram6 box26365_11_gram23
private theorem box26365_11_gram5_checked : box26365_11_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram5_run box26365_11_gram5_left_eq box26365_11_gram5_right_eq box26365_11_gram6_checked box26365_11_gram23_checked

def box26365_11_gram3 : Tree 12 := .split 0 0x0 2 4 (-139985940125674) box26365_11_gram4 box26365_11_gram5
private theorem box26365_11_gram3_checked : box26365_11_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram3_run box26365_11_gram3_left_eq box26365_11_gram3_right_eq box26365_11_gram4_checked box26365_11_gram5_checked

def box26365_11_gram50 : Tree 12 := .split 0 0x0 2 9 (-139699185165479) box26365_11_gram51 box26365_11_gram76
private theorem box26365_11_gram50_checked : box26365_11_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram50_run box26365_11_gram50_left_eq box26365_11_gram50_right_eq box26365_11_gram51_checked box26365_11_gram76_checked

def box26365_11_gram48 : Tree 12 := .split 0 0x0 2 4 (-139985940125674) box26365_11_gram49 box26365_11_gram50
private theorem box26365_11_gram48_checked : box26365_11_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_11_gram48_run box26365_11_gram48_left_eq box26365_11_gram48_right_eq box26365_11_gram49_checked box26365_11_gram50_checked

def box26365_11_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-162539828117555) box26365_11_gram3 box26365_11_gram48
private theorem box26365_11_gram2_checked : box26365_11_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram2_run box26365_11_gram2_left_eq box26365_11_gram2_right_eq box26365_11_gram3_checked box26365_11_gram48_checked

def box26365_11_gram1 : Tree 12 := .split 0 0x0 2 4 (-107806747977336) box26365_11_gram2 box26365_11_gram87
private theorem box26365_11_gram1_checked : box26365_11_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_11_gram1_run box26365_11_gram1_left_eq box26365_11_gram1_right_eq box26365_11_gram2_checked box26365_11_gram87_checked

def box26365_11_gram0 : Tree 12 := .split 10 0xa1656543a39454939043b3825261806185316031 2 9 (-116858542213403) box26365_11_gram1 box26365_11_gram114
private theorem box26365_11_gram0_checked : box26365_11_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_11_start = true :=
  Tree.checkToFrom_split_eq box26365_11_gram0_run box26365_11_gram0_left_eq box26365_11_gram0_right_eq box26365_11_gram1_checked box26365_11_gram114_checked

def box26365_11 : CoherenceTree 12 := .box box26365_11_gram0

theorem box26365_11_checked : box26365_11.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26365_11_gram0)
    box26365_11_start_eq box26365_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
