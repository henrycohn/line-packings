module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.box26365_10_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.box26365_10_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.box26365_10_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.box26365_10_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.box26365_10_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box10.box26365_10_gram102

/-! # Gram checks for row 26365 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box26365_10_gram5 : Tree 12 := .split 0 0x0 2 9 (-184920933208459) box26365_10_gram6 box26365_10_gram21
private theorem box26365_10_gram5_checked : box26365_10_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_10_gram5_run box26365_10_gram5_left_eq box26365_10_gram5_right_eq box26365_10_gram6_checked box26365_10_gram21_checked

def box26365_10_gram3 : Tree 12 := .split 0 0x0 2 4 (-141082769845351) box26365_10_gram4 box26365_10_gram5
private theorem box26365_10_gram3_checked : box26365_10_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram3_run box26365_10_gram3_left_eq box26365_10_gram3_right_eq box26365_10_gram4_checked box26365_10_gram5_checked

def box26365_10_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-161990188302143) box26365_10_gram3 box26365_10_gram44
private theorem box26365_10_gram2_checked : box26365_10_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram2_run box26365_10_gram2_left_eq box26365_10_gram2_right_eq box26365_10_gram3_checked box26365_10_gram44_checked

def box26365_10_gram1 : Tree 12 := .split 0 0x0 2 4 (-108180146741068) box26365_10_gram2 box26365_10_gram75
private theorem box26365_10_gram1_checked : box26365_10_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_10_gram1_run box26365_10_gram1_left_eq box26365_10_gram1_right_eq box26365_10_gram2_checked box26365_10_gram75_checked

def box26365_10_gram0 : Tree 12 := .split 9 0xa16565432160a39454939043608152618061 2 9 (-116128698489512) box26365_10_gram1 box26365_10_gram102
private theorem box26365_10_gram0_checked : box26365_10_gram0.checkToFrom row26365Orientation.signs (fun _ => false) box26365_10_start = true :=
  Tree.checkToFrom_split_eq box26365_10_gram0_run box26365_10_gram0_left_eq box26365_10_gram0_right_eq box26365_10_gram1_checked box26365_10_gram102_checked

def box26365_10 : CoherenceTree 12 := .box box26365_10_gram0

theorem box26365_10_checked : box26365_10.withAngles row26365Pattern row26365Orientation.signs row26365Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26365Pattern) (s := row26365Orientation.signs) (cuts := row26365Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26365_10_gram0)
    box26365_10_start_eq box26365_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
