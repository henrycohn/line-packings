module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram4
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram48
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.box23860_20_gram100

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23860_20_gram7 : Tree 12 := .split 0 0x0 1 11 (80756342850333) box23860_20_gram8 box23860_20_gram17
private theorem box23860_20_gram7_checked : box23860_20_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram6_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram7_run box23860_20_gram7_left_eq box23860_20_gram7_right_eq box23860_20_gram8_checked box23860_20_gram17_checked

def box23860_20_gram26 : Tree 12 := .split 2 0x95305310 1 11 (80756342850333) box23860_20_gram27 box23860_20_gram36
private theorem box23860_20_gram26_checked : box23860_20_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram6_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram26_run box23860_20_gram26_left_eq box23860_20_gram26_right_eq box23860_20_gram27_checked box23860_20_gram36_checked

def box23860_20_gram6 : Tree 12 := .split 3 0x4381845154b1 0 5 (187174434033530) box23860_20_gram7 box23860_20_gram26
private theorem box23860_20_gram6_checked : box23860_20_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram5_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram6_run box23860_20_gram6_left_eq box23860_20_gram6_right_eq box23860_20_gram7_checked box23860_20_gram26_checked

def box23860_20_gram47 : Tree 12 := .split 1 0x4381 0 5 (187174434033530) box23860_20_gram48 box23860_20_gram59
private theorem box23860_20_gram47_checked : box23860_20_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram47_run box23860_20_gram47_left_eq box23860_20_gram47_right_eq box23860_20_gram48_checked box23860_20_gram59_checked

def box23860_20_gram5 : Tree 12 := .split 0 0x0 1 11 (92026467647550) box23860_20_gram6 box23860_20_gram47
private theorem box23860_20_gram5_checked : box23860_20_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram3_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram5_run box23860_20_gram5_left_eq box23860_20_gram5_right_eq box23860_20_gram6_checked box23860_20_gram47_checked

def box23860_20_gram3 : Tree 12 := .split 0 0x0 0 5 (166681907905754) box23860_20_gram4 box23860_20_gram5
private theorem box23860_20_gram3_checked : box23860_20_gram3.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram3_run box23860_20_gram3_left_eq box23860_20_gram3_right_eq box23860_20_gram4_checked box23860_20_gram5_checked

def box23860_20_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 1 11 (69486218053117) box23860_20_gram2 box23860_20_gram3
private theorem box23860_20_gram1_checked : box23860_20_gram1.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram0_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram1_run box23860_20_gram1_left_eq box23860_20_gram1_right_eq box23860_20_gram2_checked box23860_20_gram3_checked

def box23860_20_gram79 : Tree 12 := .split 0 0x0 1 11 (137106966836417) box23860_20_gram80 box23860_20_gram95
private theorem box23860_20_gram79_checked : box23860_20_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram77_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram79_run box23860_20_gram79_left_eq box23860_20_gram79_right_eq box23860_20_gram80_checked box23860_20_gram95_checked

def box23860_20_gram77 : Tree 12 := .split 0 0x0 0 5 (166681907905754) box23860_20_gram78 box23860_20_gram79
private theorem box23860_20_gram77_checked : box23860_20_gram77.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram76_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram77_run box23860_20_gram77_left_eq box23860_20_gram77_right_eq box23860_20_gram78_checked box23860_20_gram79_checked

def box23860_20_gram76 : Tree 12 := .split 19 0x5021213032102153321021303210215321303210215321303210215321303210215321303210 1 11 (159647216430851) box23860_20_gram77 box23860_20_gram100
private theorem box23860_20_gram76_checked : box23860_20_gram76.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram76_run box23860_20_gram76_left_eq box23860_20_gram76_right_eq box23860_20_gram77_checked box23860_20_gram100_checked

def box23860_20_gram0 : Tree 12 := .split 3 0x215321303210 1 11 (114566717241984) box23860_20_gram1 box23860_20_gram76
private theorem box23860_20_gram0_checked : box23860_20_gram0.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_start = true :=
  Tree.checkToFrom_split_eq box23860_20_gram0_run box23860_20_gram0_left_eq box23860_20_gram0_right_eq box23860_20_gram1_checked box23860_20_gram76_checked

def box23860_20 : CoherenceTree 12 := .box box23860_20_gram0

theorem box23860_20_checked : box23860_20.withAngles row23860Pattern row23860Orientation.signs row23860Cuts
    (fun _ _ => false) (207482242207841, 207666960161307) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23860Pattern) (s := row23860Orientation.signs) (cuts := row23860Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207666960161307)) (t := box23860_20_gram0)
    box23860_20_start_eq box23860_20_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
