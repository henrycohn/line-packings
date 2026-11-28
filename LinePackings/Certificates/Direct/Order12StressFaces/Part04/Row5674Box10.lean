module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram41
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram74
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram108
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.box5674_10_gram144

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5674_10_gram19 : Tree 12 := .split 0 0x0 1 9 (66115196030450) box5674_10_gram20 box5674_10_gram41
private theorem box5674_10_gram19_checked : box5674_10_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram19_run box5674_10_gram19_left_eq box5674_10_gram19_right_eq box5674_10_gram20_checked box5674_10_gram41_checked

def box5674_10_gram3 : Tree 12 := .split 0 0x0 7 9 (-161990188302143) box5674_10_gram4 box5674_10_gram19
private theorem box5674_10_gram3_checked : box5674_10_gram3.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram3_run box5674_10_gram3_left_eq box5674_10_gram3_right_eq box5674_10_gram4_checked box5674_10_gram19_checked

def box5674_10_gram2 : Tree 12 := .split 0 0x0 3 9 (-128934551130644) box5674_10_gram3 box5674_10_gram54
private theorem box5674_10_gram2_checked : box5674_10_gram2.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram2_run box5674_10_gram2_left_eq box5674_10_gram2_right_eq box5674_10_gram3_checked box5674_10_gram54_checked

def box5674_10_gram1 : Tree 12 := .split 18 0x603272305320321021303210326121303210326121303210326121303210326121303210 1 9 (107824673196651) box5674_10_gram2 box5674_10_gram65
private theorem box5674_10_gram1_checked : box5674_10_gram1.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram1_run box5674_10_gram1_left_eq box5674_10_gram1_right_eq box5674_10_gram2_checked box5674_10_gram65_checked

def box5674_10_gram73 : Tree 12 := .split 0 0x0 1 9 (66115196030450) box5674_10_gram74 box5674_10_gram99
private theorem box5674_10_gram73_checked : box5674_10_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram72_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram73_run box5674_10_gram73_left_eq box5674_10_gram73_right_eq box5674_10_gram74_checked box5674_10_gram99_checked

def box5674_10_gram72 : Tree 12 := .split 1 0x9073 7 9 (-70267208676881) box5674_10_gram73 box5674_10_gram108
private theorem box5674_10_gram72_checked : box5674_10_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram71_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram72_run box5674_10_gram72_left_eq box5674_10_gram72_right_eq box5674_10_gram73_checked box5674_10_gram108_checked

def box5674_10_gram71 : Tree 12 := .split 0 0x0 3 9 (-128934551130644) box5674_10_gram72 box5674_10_gram119
private theorem box5674_10_gram71_checked : box5674_10_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram70_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram71_run box5674_10_gram71_left_eq box5674_10_gram71_right_eq box5674_10_gram72_checked box5674_10_gram119_checked

def box5674_10_gram70 : Tree 12 := .split 12 0x3210b2637230213032106032326121303210326121303210 1 9 (107824673196651) box5674_10_gram71 box5674_10_gram144
private theorem box5674_10_gram70_checked : box5674_10_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram70_run box5674_10_gram70_left_eq box5674_10_gram70_right_eq box5674_10_gram71_checked box5674_10_gram144_checked

def box5674_10_gram0 : Tree 12 := .split 13 0x21303210326121303210326121303210b1636592326121303210 7 9 (-116128698489512) box5674_10_gram1 box5674_10_gram70
private theorem box5674_10_gram0_checked : box5674_10_gram0.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_start = true :=
  Tree.checkToFrom_split_eq box5674_10_gram0_run box5674_10_gram0_left_eq box5674_10_gram0_right_eq box5674_10_gram1_checked box5674_10_gram70_checked

def box5674_10 : CoherenceTree 12 := .box box5674_10_gram0

theorem box5674_10_checked : box5674_10.withAngles row5674Pattern row5674Orientation.signs row5674Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5674Pattern) (s := row5674Orientation.signs) (cuts := row5674Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box5674_10_gram0)
    box5674_10_start_eq box5674_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
