module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10.box21110_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10.box21110_10_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10.box21110_10_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10.box21110_10_gram26
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10.box21110_10_gram35
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10.box21110_10_gram45
public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box10.box21110_10_gram54

/-! # Gram checks for row 21110 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21110_10_gram5 : Tree 12 := .split 0 0x0 1 2 (84284520515654) box21110_10_gram6 box21110_10_gram17
private theorem box21110_10_gram5_checked : box21110_10_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_10_gram5_run box21110_10_gram5_left_eq box21110_10_gram5_right_eq box21110_10_gram6_checked box21110_10_gram17_checked

def box21110_10_gram25 : Tree 12 := .split 2 0x92535321 0 7 (187945160228583) box21110_10_gram26 box21110_10_gram35
private theorem box21110_10_gram25_checked : box21110_10_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box21110_10_gram25_run box21110_10_gram25_left_eq box21110_10_gram25_right_eq box21110_10_gram26_checked box21110_10_gram35_checked

def box21110_10_gram44 : Tree 12 := .split 12 0x213032106540213054103210502121303210846321303210 0 7 (187945160228583) box21110_10_gram45 box21110_10_gram54
private theorem box21110_10_gram44_checked : box21110_10_gram44.checkToFrom row21110Orientation.signs (fun _ => false) box21110_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box21110_10_gram44_run box21110_10_gram44_left_eq box21110_10_gram44_right_eq box21110_10_gram45_checked box21110_10_gram54_checked

def box21110_10_gram24 : Tree 12 := .split 0 0x0 1 2 (84284520515654) box21110_10_gram25 box21110_10_gram44
private theorem box21110_10_gram24_checked : box21110_10_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_10_gram24_run box21110_10_gram24_left_eq box21110_10_gram24_right_eq box21110_10_gram25_checked box21110_10_gram44_checked

def box21110_10_gram4 : Tree 12 := .split 8 0x21303210215321303210215321303210 0 7 (168038642342392) box21110_10_gram5 box21110_10_gram24
private theorem box21110_10_gram4_checked : box21110_10_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_10_gram4_run box21110_10_gram4_left_eq box21110_10_gram4_right_eq box21110_10_gram5_checked box21110_10_gram24_checked

def box21110_10_gram0 : Tree 12 := .split 5 0x90438531634054206310 0 7 (128225606570011) box21110_10_gram1 box21110_10_gram4
private theorem box21110_10_gram0_checked : box21110_10_gram0.checkToFrom row21110Orientation.signs (fun _ => false) box21110_10_start = true :=
  Tree.checkToFrom_split_eq box21110_10_gram0_run box21110_10_gram0_left_eq box21110_10_gram0_right_eq box21110_10_gram1_checked box21110_10_gram4_checked

def box21110_10 : CoherenceTree 12 := .box box21110_10_gram0

theorem box21110_10_checked : box21110_10.withAngles row21110Pattern row21110Orientation.signs row21110Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21110Pattern) (s := row21110Orientation.signs) (cuts := row21110Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box21110_10_gram0)
    box21110_10_start_eq box21110_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
