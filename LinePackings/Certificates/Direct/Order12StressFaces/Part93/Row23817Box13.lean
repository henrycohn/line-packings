module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram24
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram37
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box13.box23817_13_gram78

/-! # Gram checks for row 23817 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_13_gram14 : Tree 12 := .split 3 0x605250212160 0 7 (154560461765288) box23817_13_gram15 box23817_13_gram24
private theorem box23817_13_gram14_checked : box23817_13_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box23817_13_gram14_run box23817_13_gram14_left_eq box23817_13_gram14_right_eq box23817_13_gram15_checked box23817_13_gram24_checked

def box23817_13_gram13 : Tree 12 := .split 0 0x0 1 2 (87798559141347) box23817_13_gram14 box23817_13_gram37
private theorem box23817_13_gram13_checked : box23817_13_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box23817_13_gram13_run box23817_13_gram13_left_eq box23817_13_gram13_right_eq box23817_13_gram14_checked box23817_13_gram37_checked

def box23817_13_gram48 : Tree 12 := .split 0 0x0 1 2 (74949481568753) box23817_13_gram49 box23817_13_gram50
private theorem box23817_13_gram48_checked : box23817_13_gram48.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box23817_13_gram48_run box23817_13_gram48_left_eq box23817_13_gram48_right_eq box23817_13_gram49_checked box23817_13_gram50_checked

def box23817_13_gram59 : Tree 12 := .split 16 0xb13281328271b382813282718132827171608132827176217160617576217120 1 2 (74949481568753) box23817_13_gram60 box23817_13_gram61
private theorem box23817_13_gram59_checked : box23817_13_gram59.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box23817_13_gram59_run box23817_13_gram59_left_eq box23817_13_gram59_right_eq box23817_13_gram60_checked box23817_13_gram61_checked

def box23817_13_gram47 : Tree 12 := .split 8 0x32106152605250212160605250212160 0 7 (190826811145478) box23817_13_gram48 box23817_13_gram59
private theorem box23817_13_gram47_checked : box23817_13_gram47.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box23817_13_gram47_run box23817_13_gram47_left_eq box23817_13_gram47_right_eq box23817_13_gram48_checked box23817_13_gram59_checked

def box23817_13_gram68 : Tree 12 := .split 11 0x42614251916021303210546161522130321021303210 0 7 (190826811145478) box23817_13_gram69 box23817_13_gram78
private theorem box23817_13_gram68_checked : box23817_13_gram68.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box23817_13_gram68_run box23817_13_gram68_left_eq box23817_13_gram68_right_eq box23817_13_gram69_checked box23817_13_gram78_checked

def box23817_13_gram46 : Tree 12 := .split 0 0x0 1 2 (87798559141347) box23817_13_gram47 box23817_13_gram68
private theorem box23817_13_gram46_checked : box23817_13_gram46.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box23817_13_gram46_run box23817_13_gram46_left_eq box23817_13_gram46_right_eq box23817_13_gram47_checked box23817_13_gram68_checked

def box23817_13_gram12 : Tree 12 := .split 0 0x0 0 7 (172693636455383) box23817_13_gram13 box23817_13_gram46
private theorem box23817_13_gram12_checked : box23817_13_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_13_gram12_run box23817_13_gram12_left_eq box23817_13_gram12_right_eq box23817_13_gram13_checked box23817_13_gram46_checked

def box23817_13_gram0 : Tree 12 := .split 1 0xb062 0 7 (136427287075193) box23817_13_gram1 box23817_13_gram12
private theorem box23817_13_gram0_checked : box23817_13_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_13_start = true :=
  Tree.checkToFrom_split_eq box23817_13_gram0_run box23817_13_gram0_left_eq box23817_13_gram0_right_eq box23817_13_gram1_checked box23817_13_gram12_checked

def box23817_13 : CoherenceTree 12 := .box box23817_13_gram0

theorem box23817_13_checked : box23817_13.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23817_13_gram0)
    box23817_13_start_eq box23817_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
