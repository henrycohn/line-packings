module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram13
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram30
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box10.box27970_10_gram108

/-! # Gram checks for row 27970 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27970_10_gram12 : Tree 12 := .split 0 0x0 1 11 (52730554661198) box27970_10_gram13 box27970_10_gram30
private theorem box27970_10_gram12_checked : box27970_10_gram12.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram12_run box27970_10_gram12_left_eq box27970_10_gram12_right_eq box27970_10_gram13_checked box27970_10_gram30_checked

def box27970_10_gram2 : Tree 12 := .split 0 0x0 3 11 (-161990188302143) box27970_10_gram3 box27970_10_gram12
private theorem box27970_10_gram2_checked : box27970_10_gram2.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram2_run box27970_10_gram2_left_eq box27970_10_gram2_right_eq box27970_10_gram3_checked box27970_10_gram12_checked

def box27970_10_gram1 : Tree 12 := .split 0 0x0 1 11 (81055390458147) box27970_10_gram2 box27970_10_gram49
private theorem box27970_10_gram1_checked : box27970_10_gram1.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram1_run box27970_10_gram1_left_eq box27970_10_gram1_right_eq box27970_10_gram2_checked box27970_10_gram49_checked

def box27970_10_gram72 : Tree 12 := .split 1 0xb451 3 11 (-93197953583197) box27970_10_gram73 box27970_10_gram88
private theorem box27970_10_gram72_checked : box27970_10_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram72_run box27970_10_gram72_left_eq box27970_10_gram72_right_eq box27970_10_gram73_checked box27970_10_gram88_checked

def box27970_10_gram54 : Tree 12 := .split 0 0x0 1 11 (68964585593736) box27970_10_gram55 box27970_10_gram72
private theorem box27970_10_gram54_checked : box27970_10_gram54.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram54_run box27970_10_gram54_left_eq box27970_10_gram54_right_eq box27970_10_gram55_checked box27970_10_gram72_checked

def box27970_10_gram53 : Tree 12 := .split 0 0x0 3 11 (-70267208676881) box27970_10_gram54 box27970_10_gram101
private theorem box27970_10_gram53_checked : box27970_10_gram53.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box27970_10_gram53_run box27970_10_gram53_left_eq box27970_10_gram53_right_eq box27970_10_gram54_checked box27970_10_gram101_checked

def box27970_10_gram52 : Tree 12 := .split 1 0xb093 1 11 (113523452323222) box27970_10_gram53 box27970_10_gram108
private theorem box27970_10_gram52_checked : box27970_10_gram52.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27970_10_gram52_run box27970_10_gram52_left_eq box27970_10_gram52_right_eq box27970_10_gram53_checked box27970_10_gram108_checked

def box27970_10_gram0 : Tree 12 := .split 11 0x32102130321021303210a09321303210b286a3958271 3 11 (-116128698489512) box27970_10_gram1 box27970_10_gram52
private theorem box27970_10_gram0_checked : box27970_10_gram0.checkToFrom row27970Orientation.signs (fun _ => false) box27970_10_start = true :=
  Tree.checkToFrom_split_eq box27970_10_gram0_run box27970_10_gram0_left_eq box27970_10_gram0_right_eq box27970_10_gram1_checked box27970_10_gram52_checked

def box27970_10 : CoherenceTree 12 := .box box27970_10_gram0

theorem box27970_10_checked : box27970_10.withAngles row27970Pattern row27970Orientation.signs row27970Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27970Pattern) (s := row27970Orientation.signs) (cuts := row27970Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27970_10_gram0)
    box27970_10_start_eq box27970_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
