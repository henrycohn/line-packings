module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram29
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram33
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram40
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram51
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram65
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram85
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram100
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram110
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram117
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram131
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram135
public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.box23817_15_gram142

/-! # Gram checks for row 23817 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23817_15_gram17 : Tree 12 := .split 2 0x71607620 1 2 (76771249129889) box23817_15_gram18 box23817_15_gram19
private theorem box23817_15_gram17_checked : box23817_15_gram17.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram17_run box23817_15_gram17_left_eq box23817_15_gram17_right_eq box23817_15_gram18_checked box23817_15_gram19_checked

def box23817_15_gram32 : Tree 12 := .split 6 0x546192539153615253213210 0 7 (164715712679026) box23817_15_gram33 box23817_15_gram40
private theorem box23817_15_gram32_checked : box23817_15_gram32.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram32_run box23817_15_gram32_left_eq box23817_15_gram32_right_eq box23817_15_gram33_checked box23817_15_gram40_checked

def box23817_15_gram28 : Tree 12 := .split 0 0x0 1 2 (76771249129889) box23817_15_gram29 box23817_15_gram32
private theorem box23817_15_gram28_checked : box23817_15_gram28.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram28_run box23817_15_gram28_left_eq box23817_15_gram28_right_eq box23817_15_gram29_checked box23817_15_gram32_checked

def box23817_15_gram16 : Tree 12 := .split 4 0x6052502142602160 0 7 (155719083684944) box23817_15_gram17 box23817_15_gram28
private theorem box23817_15_gram16_checked : box23817_15_gram16.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram16_run box23817_15_gram16_left_eq box23817_15_gram16_right_eq box23817_15_gram17_checked box23817_15_gram28_checked

def box23817_15_gram15 : Tree 12 := .split 0 0x0 1 2 (89422336404581) box23817_15_gram16 box23817_15_gram51
private theorem box23817_15_gram15_checked : box23817_15_gram15.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram15_run box23817_15_gram15_left_eq box23817_15_gram15_right_eq box23817_15_gram16_checked box23817_15_gram51_checked

def box23817_15_gram69 : Tree 12 := .split 1 0xa072 1 2 (83096792767235) box23817_15_gram70 box23817_15_gram77
private theorem box23817_15_gram69_checked : box23817_15_gram69.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram68_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram69_run box23817_15_gram69_left_eq box23817_15_gram69_right_eq box23817_15_gram70_checked box23817_15_gram77_checked

def box23817_15_gram84 : Tree 12 := .split 0 0x0 1 2 (83096792767235) box23817_15_gram85 box23817_15_gram92
private theorem box23817_15_gram84_checked : box23817_15_gram84.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram68_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram84_run box23817_15_gram84_left_eq box23817_15_gram84_right_eq box23817_15_gram85_checked box23817_15_gram92_checked

def box23817_15_gram68 : Tree 12 := .split 6 0xa27654619253615276217120 0 7 (182708970667191) box23817_15_gram69 box23817_15_gram84
private theorem box23817_15_gram68_checked : box23817_15_gram68.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram68_run box23817_15_gram68_left_eq box23817_15_gram68_right_eq box23817_15_gram69_checked box23817_15_gram84_checked

def box23817_15_gram64 : Tree 12 := .split 0 0x0 1 2 (76771249129889) box23817_15_gram65 box23817_15_gram68
private theorem box23817_15_gram64_checked : box23817_15_gram64.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram64_run box23817_15_gram64_left_eq box23817_15_gram64_right_eq box23817_15_gram65_checked box23817_15_gram68_checked

def box23817_15_gram104 : Tree 12 := .split 46 0xb263b38282714261b061406164b0a276b1328132a58182714061a64164b0b061406164b0b382a1728532b13281328271b061a690a276a076b263b382b13281328271b263b3828132827181328271a690716081328271a64176217160 1 2 (83096792767235) box23817_15_gram105 box23817_15_gram110
private theorem box23817_15_gram104_checked : box23817_15_gram104.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram104_run box23817_15_gram104_left_eq box23817_15_gram104_right_eq box23817_15_gram105_checked box23817_15_gram110_checked

def box23817_15_gram103 : Tree 12 := .split 6 0x635261526052425150213210 0 7 (200702228655356) box23817_15_gram104 box23817_15_gram117
private theorem box23817_15_gram103_checked : box23817_15_gram103.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram99_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram103_run box23817_15_gram103_left_eq box23817_15_gram103_right_eq box23817_15_gram104_checked box23817_15_gram117_checked

def box23817_15_gram99 : Tree 12 := .split 15 0x8132827181328271813282717160a0768132827176217160617576217120 1 2 (76771249129889) box23817_15_gram100 box23817_15_gram103
private theorem box23817_15_gram99_checked : box23817_15_gram99.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram99_run box23817_15_gram99_left_eq box23817_15_gram99_right_eq box23817_15_gram100_checked box23817_15_gram103_checked

def box23817_15_gram63 : Tree 12 := .split 9 0x216032106152605250212160605250212160 0 7 (191705599661274) box23817_15_gram64 box23817_15_gram99
private theorem box23817_15_gram63_checked : box23817_15_gram63.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram63_run box23817_15_gram63_left_eq box23817_15_gram63_right_eq box23817_15_gram64_checked box23817_15_gram99_checked

def box23817_15_gram123 : Tree 12 := .split 0 0x0 1 2 (98583023166304) box23817_15_gram124 box23817_15_gram131
private theorem box23817_15_gram123_checked : box23817_15_gram123.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram122_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram123_run box23817_15_gram123_left_eq box23817_15_gram123_right_eq box23817_15_gram124_checked box23817_15_gram131_checked

def box23817_15_gram134 : Tree 12 := .split 0 0x0 1 2 (98583023166304) box23817_15_gram135 box23817_15_gram142
private theorem box23817_15_gram134_checked : box23817_15_gram134.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram122_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram134_run box23817_15_gram134_left_eq box23817_15_gram134_right_eq box23817_15_gram135_checked box23817_15_gram142_checked

def box23817_15_gram122 : Tree 12 := .split 10 0x91602130321054616152b3212130321021303210 0 7 (191705599661274) box23817_15_gram123 box23817_15_gram134
private theorem box23817_15_gram122_checked : box23817_15_gram122.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram122_run box23817_15_gram122_left_eq box23817_15_gram122_right_eq box23817_15_gram123_checked box23817_15_gram134_checked

def box23817_15_gram62 : Tree 12 := .split 0 0x0 1 2 (89422336404581) box23817_15_gram63 box23817_15_gram122
private theorem box23817_15_gram62_checked : box23817_15_gram62.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram62_run box23817_15_gram62_left_eq box23817_15_gram62_right_eq box23817_15_gram63_checked box23817_15_gram122_checked

def box23817_15_gram14 : Tree 12 := .split 0 0x0 0 7 (173712341673109) box23817_15_gram15 box23817_15_gram62
private theorem box23817_15_gram14_checked : box23817_15_gram14.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram14_run box23817_15_gram14_left_eq box23817_15_gram14_right_eq box23817_15_gram15_checked box23817_15_gram62_checked

def box23817_15_gram0 : Tree 12 := .split 2 0xb0628531 0 7 (137725825696780) box23817_15_gram1 box23817_15_gram14
private theorem box23817_15_gram0_checked : box23817_15_gram0.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_start = true :=
  Tree.checkToFrom_split_eq box23817_15_gram0_run box23817_15_gram0_left_eq box23817_15_gram0_right_eq box23817_15_gram1_checked box23817_15_gram14_checked

def box23817_15 : CoherenceTree 12 := .box box23817_15_gram0

theorem box23817_15_checked : box23817_15.withAngles row23817Pattern row23817Orientation.signs row23817Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23817Pattern) (s := row23817Orientation.signs) (cuts := row23817Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23817_15_gram0)
    box23817_15_start_eq box23817_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
