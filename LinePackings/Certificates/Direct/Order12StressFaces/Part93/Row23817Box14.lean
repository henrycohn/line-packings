module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram31
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram61
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram68
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram78
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram83
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram87
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram99
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.box23817_14_gram106

/-! # Gram checks for row 23817 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_14_gram30 : Tree 12 := .split 6 0x546192539153615253213210 0 7 (164171401304217) box23817_14_gram31 box23817_14_gram36
private theorem box23817_14_gram30_checked : box23817_14_gram30.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram30_run box23817_14_gram30_left_eq box23817_14_gram30_right_eq box23817_14_gram31_checked box23817_14_gram36_checked

def box23817_14_gram26 : Tree 12 := .split 0 0x0 1 2 (75859591347630) box23817_14_gram27 box23817_14_gram30
private theorem box23817_14_gram26_checked : box23817_14_gram26.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram26_run box23817_14_gram26_left_eq box23817_14_gram26_right_eq box23817_14_gram27_checked box23817_14_gram30_checked

def box23817_14_gram16 : Tree 12 := .split 4 0x2160605250212160 0 7 (155139797216560) box23817_14_gram17 box23817_14_gram26
private theorem box23817_14_gram16_checked : box23817_14_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box23817_14_gram16_run box23817_14_gram16_left_eq box23817_14_gram16_right_eq box23817_14_gram17_checked box23817_14_gram26_checked

def box23817_14_gram15 : Tree 12 := .split 0 0x0 1 2 (88609562211888) box23817_14_gram16 box23817_14_gram43
private theorem box23817_14_gram15_checked : box23817_14_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box23817_14_gram15_run box23817_14_gram15_left_eq box23817_14_gram15_right_eq box23817_14_gram16_checked box23817_14_gram43_checked

def box23817_14_gram60 : Tree 12 := .split 12 0xa276546192539153615260527621b3215321502171203210 0 7 (182234609479532) box23817_14_gram61 box23817_14_gram68
private theorem box23817_14_gram60_checked : box23817_14_gram60.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram60_run box23817_14_gram60_left_eq box23817_14_gram60_right_eq box23817_14_gram61_checked box23817_14_gram68_checked

def box23817_14_gram56 : Tree 12 := .split 0 0x0 1 2 (75859591347630) box23817_14_gram57 box23817_14_gram60
private theorem box23817_14_gram56_checked : box23817_14_gram56.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box23817_14_gram56_run box23817_14_gram56_left_eq box23817_14_gram56_right_eq box23817_14_gram57_checked box23817_14_gram60_checked

def box23817_14_gram77 : Tree 12 := .split 8 0xb1626352615260524251532150213210 0 7 (200297817654848) box23817_14_gram78 box23817_14_gram83
private theorem box23817_14_gram77_checked : box23817_14_gram77.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram77_run box23817_14_gram77_left_eq box23817_14_gram77_right_eq box23817_14_gram78_checked box23817_14_gram83_checked

def box23817_14_gram75 : Tree 12 := .split 6 0x813282717160617576217120 1 2 (75859591347630) box23817_14_gram76 box23817_14_gram77
private theorem box23817_14_gram75_checked : box23817_14_gram75.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram75_run box23817_14_gram75_left_eq box23817_14_gram75_right_eq box23817_14_gram76_checked box23817_14_gram77_checked

def box23817_14_gram55 : Tree 12 := .split 6 0x216032106152605250212160 0 7 (191266213567190) box23817_14_gram56 box23817_14_gram75
private theorem box23817_14_gram55_checked : box23817_14_gram55.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box23817_14_gram55_run box23817_14_gram55_left_eq box23817_14_gram55_right_eq box23817_14_gram56_checked box23817_14_gram75_checked

def box23817_14_gram98 : Tree 12 := .split 1 0x7320 1 2 (97816370442941) box23817_14_gram99 box23817_14_gram106
private theorem box23817_14_gram98_checked : box23817_14_gram98.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram98_run box23817_14_gram98_left_eq box23817_14_gram98_right_eq box23817_14_gram99_checked box23817_14_gram106_checked

def box23817_14_gram86 : Tree 12 := .split 12 0x916021303210546121303210615221303210b32121303210 0 7 (191266213567190) box23817_14_gram87 box23817_14_gram98
private theorem box23817_14_gram86_checked : box23817_14_gram86.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram86_run box23817_14_gram86_left_eq box23817_14_gram86_right_eq box23817_14_gram87_checked box23817_14_gram98_checked

def box23817_14_gram54 : Tree 12 := .split 0 0x0 1 2 (88609562211888) box23817_14_gram55 box23817_14_gram86
private theorem box23817_14_gram54_checked : box23817_14_gram54.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram54_run box23817_14_gram54_left_eq box23817_14_gram54_right_eq box23817_14_gram55_checked box23817_14_gram86_checked

def box23817_14_gram14 : Tree 12 := .split 0 0x0 0 7 (173203005391875) box23817_14_gram15 box23817_14_gram54
private theorem box23817_14_gram14_checked : box23817_14_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram14_run box23817_14_gram14_left_eq box23817_14_gram14_right_eq box23817_14_gram15_checked box23817_14_gram54_checked

def box23817_14_gram0 : Tree 12 := .split 1 0xb062 0 7 (137076589041245) box23817_14_gram1 box23817_14_gram14
private theorem box23817_14_gram0_checked : box23817_14_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_start = true :=
  Tree.checkToFrom_split_eq box23817_14_gram0_run box23817_14_gram0_left_eq box23817_14_gram0_right_eq box23817_14_gram1_checked box23817_14_gram14_checked

def box23817_14 : CoherenceTree 12 := .box box23817_14_gram0

theorem box23817_14_checked : box23817_14.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23817_14_gram0)
    box23817_14_start_eq box23817_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
