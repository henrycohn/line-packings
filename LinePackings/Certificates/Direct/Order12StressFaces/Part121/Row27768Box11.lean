module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.box27768_11_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.box27768_11_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.box27768_11_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.box27768_11_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.box27768_11_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.box27768_11_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.box27768_11_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box11.box27768_11_gram90

/-! # Gram checks for row 27768 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27768_11_gram8 : Tree 12 := .split 0 0x0 1 2 (57732647687771) box27768_11_gram9 box27768_11_gram18
private theorem box27768_11_gram8_checked : box27768_11_gram8.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram8_run box27768_11_gram8_left_eq box27768_11_gram8_right_eq box27768_11_gram9_checked box27768_11_gram18_checked

def box27768_11_gram2 : Tree 12 := .split 0 0x0 0 5 (74273345197498) box27768_11_gram3 box27768_11_gram8
private theorem box27768_11_gram2_checked : box27768_11_gram2.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram2_run box27768_11_gram2_left_eq box27768_11_gram2_right_eq box27768_11_gram3_checked box27768_11_gram8_checked

def box27768_11_gram1 : Tree 12 := .split 0 0x0 1 2 (89969324970444) box27768_11_gram2 box27768_11_gram41
private theorem box27768_11_gram1_checked : box27768_11_gram1.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram1_run box27768_11_gram1_left_eq box27768_11_gram1_right_eq box27768_11_gram2_checked box27768_11_gram41_checked

def box27768_11_gram56 : Tree 12 := .split 1 0x4051 1 2 (57732647687771) box27768_11_gram57 box27768_11_gram72
private theorem box27768_11_gram56_checked : box27768_11_gram56.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram56_run box27768_11_gram56_left_eq box27768_11_gram56_right_eq box27768_11_gram57_checked box27768_11_gram72_checked

def box27768_11_gram55 : Tree 12 := .split 0 0x0 0 5 (163571857746970) box27768_11_gram56 box27768_11_gram85
private theorem box27768_11_gram55_checked : box27768_11_gram55.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box27768_11_gram55_run box27768_11_gram55_left_eq box27768_11_gram55_right_eq box27768_11_gram56_checked box27768_11_gram85_checked

def box27768_11_gram54 : Tree 12 := .split 0 0x0 1 2 (89969324970444) box27768_11_gram55 box27768_11_gram90
private theorem box27768_11_gram54_checked : box27768_11_gram54.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_11_gram54_run box27768_11_gram54_left_eq box27768_11_gram54_right_eq box27768_11_gram55_checked box27768_11_gram90_checked

def box27768_11_gram0 : Tree 12 := .split 7 0x21303210b26475a1924021303210 0 5 (118922601472234) box27768_11_gram1 box27768_11_gram54
private theorem box27768_11_gram0_checked : box27768_11_gram0.checkToFrom row27768Orientation.signs (fun _ => false) box27768_11_start = true :=
  Tree.checkToFrom_split_eq box27768_11_gram0_run box27768_11_gram0_left_eq box27768_11_gram0_right_eq box27768_11_gram1_checked box27768_11_gram54_checked

def box27768_11 : CoherenceTree 12 := .box box27768_11_gram0

theorem box27768_11_checked : box27768_11.withAngles row27768Pattern row27768Orientation.signs row27768Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27768Pattern) (s := row27768Orientation.signs) (cuts := row27768Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27768_11_gram0)
    box27768_11_start_eq box27768_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
