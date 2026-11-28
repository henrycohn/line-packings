module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.box29512_10_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.box29512_10_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.box29512_10_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.box29512_10_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.box29512_10_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box10.box29512_10_gram118

/-! # Gram checks for row 29512 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box29512_10_gram59 : Tree 12 := .split 1 0x8340 4 8 (-93197953583197) box29512_10_gram60 box29512_10_gram99
private theorem box29512_10_gram59_checked : box29512_10_gram59.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram59_run box29512_10_gram59_left_eq box29512_10_gram59_right_eq box29512_10_gram60_checked box29512_10_gram99_checked

def box29512_10_gram49 : Tree 12 := .split 0 0x0 0 8 (163038303686166) box29512_10_gram50 box29512_10_gram59
private theorem box29512_10_gram49_checked : box29512_10_gram49.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box29512_10_gram49_run box29512_10_gram49_left_eq box29512_10_gram49_right_eq box29512_10_gram50_checked box29512_10_gram59_checked

def box29512_10_gram48 : Tree 12 := .split 0 0x0 4 8 (-70267208676881) box29512_10_gram49 box29512_10_gram118
private theorem box29512_10_gram48_checked : box29512_10_gram48.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram48_run box29512_10_gram48_left_eq box29512_10_gram48_right_eq box29512_10_gram49_checked box29512_10_gram118_checked

def box29512_10_gram42 : Tree 12 := .split 0 0x0 0 8 (118224929257558) box29512_10_gram43 box29512_10_gram48
private theorem box29512_10_gram42_checked : box29512_10_gram42.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box29512_10_gram42_run box29512_10_gram42_left_eq box29512_10_gram42_right_eq box29512_10_gram43_checked box29512_10_gram48_checked

def box29512_10_gram0 : Tree 12 := .split 10 0xa74054a3a153a043953142703270734071407310 4 8 (-116128698489512) box29512_10_gram1 box29512_10_gram42
private theorem box29512_10_gram0_checked : box29512_10_gram0.checkToFrom row29512Orientation.signs (fun _ => false) box29512_10_start = true :=
  Tree.checkToFrom_split_eq box29512_10_gram0_run box29512_10_gram0_left_eq box29512_10_gram0_right_eq box29512_10_gram1_checked box29512_10_gram42_checked

def box29512_10 : CoherenceTree 12 := .box box29512_10_gram0

theorem box29512_10_checked : box29512_10.withAngles row29512Pattern row29512Orientation.signs row29512Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29512Pattern) (s := row29512Orientation.signs) (cuts := row29512Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box29512_10_gram0)
    box29512_10_start_eq box29512_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
