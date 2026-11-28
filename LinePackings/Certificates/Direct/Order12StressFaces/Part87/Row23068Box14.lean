module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram9
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram32
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram39
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram56
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram73
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram89
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram96
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram103
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram116
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram123
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram147
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram163
public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.box23068_14_gram178

/-! # Gram checks for row 23068 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23068_14_gram5 : Tree 12 := .split 24 0x43902130321071327032405154b1b460213032106152b0527632b251405121303210635254b165703250715021505310 1 11 (42684466372410) box23068_14_gram6 box23068_14_gram9
private theorem box23068_14_gram5_checked : box23068_14_gram5.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram5_run box23068_14_gram5_left_eq box23068_14_gram5_right_eq box23068_14_gram6_checked box23068_14_gram9_checked

def box23068_14_gram4 : Tree 12 := .split 3 0xb941b460b051 0 5 (187845852970152) box23068_14_gram5 box23068_14_gram18
private theorem box23068_14_gram4_checked : box23068_14_gram4.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram4_run box23068_14_gram4_left_eq box23068_14_gram4_right_eq box23068_14_gram5_checked box23068_14_gram18_checked

def box23068_14_gram31 : Tree 12 := .split 1 0x61b5 0 5 (177104068583975) box23068_14_gram32 box23068_14_gram39
private theorem box23068_14_gram31_checked : box23068_14_gram31.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram31_run box23068_14_gram31_left_eq box23068_14_gram31_right_eq box23068_14_gram32_checked box23068_14_gram39_checked

def box23068_14_gram48 : Tree 12 := .split 4 0x805185b1b781b051 0 5 (177104068583975) box23068_14_gram49 box23068_14_gram56
private theorem box23068_14_gram48_checked : box23068_14_gram48.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram48_run box23068_14_gram48_left_eq box23068_14_gram48_right_eq box23068_14_gram49_checked box23068_14_gram56_checked

def box23068_14_gram30 : Tree 12 := .split 0 0x0 1 11 (70496674599811) box23068_14_gram31 box23068_14_gram48
private theorem box23068_14_gram30_checked : box23068_14_gram30.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram30_run box23068_14_gram30_left_eq box23068_14_gram30_right_eq box23068_14_gram31_checked box23068_14_gram48_checked

def box23068_14_gram72 : Tree 12 := .split 2 0xb310b051 0 5 (198587637356329) box23068_14_gram73 box23068_14_gram80
private theorem box23068_14_gram72_checked : box23068_14_gram72.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram72_run box23068_14_gram72_left_eq box23068_14_gram72_right_eq box23068_14_gram73_checked box23068_14_gram80_checked

def box23068_14_gram88 : Tree 12 := .split 3 0xb762b2512150 1 11 (77449726656661) box23068_14_gram89 box23068_14_gram96
private theorem box23068_14_gram88_checked : box23068_14_gram88.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram88_run box23068_14_gram88_left_eq box23068_14_gram88_right_eq box23068_14_gram89_checked box23068_14_gram96_checked

def box23068_14_gram87 : Tree 12 := .split 3 0x805185b1ba81 0 5 (198587637356329) box23068_14_gram88 box23068_14_gram103
private theorem box23068_14_gram87_checked : box23068_14_gram87.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram87_run box23068_14_gram87_left_eq box23068_14_gram87_right_eq box23068_14_gram88_checked box23068_14_gram103_checked

def box23068_14_gram71 : Tree 12 := .split 2 0x61b57150 1 11 (70496674599811) box23068_14_gram72 box23068_14_gram87
private theorem box23068_14_gram71_checked : box23068_14_gram71.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram71_run box23068_14_gram71_left_eq box23068_14_gram71_right_eq box23068_14_gram72_checked box23068_14_gram87_checked

def box23068_14_gram29 : Tree 12 := .split 1 0xba81 0 5 (187845852970152) box23068_14_gram30 box23068_14_gram71
private theorem box23068_14_gram29_checked : box23068_14_gram29.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram29_run box23068_14_gram29_left_eq box23068_14_gram29_right_eq box23068_14_gram30_checked box23068_14_gram71_checked

def box23068_14_gram3 : Tree 12 := .split 0 0x0 1 11 (56590570486111) box23068_14_gram4 box23068_14_gram29
private theorem box23068_14_gram3_checked : box23068_14_gram3.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram3_run box23068_14_gram3_left_eq box23068_14_gram3_right_eq box23068_14_gram4_checked box23068_14_gram29_checked

def box23068_14_gram1 : Tree 12 := .split 16 0x5021213071203210215370322130321021532130321021533210215321303210 0 5 (166362284197799) box23068_14_gram2 box23068_14_gram3
private theorem box23068_14_gram1_checked : box23068_14_gram1.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram1_run box23068_14_gram1_left_eq box23068_14_gram1_right_eq box23068_14_gram2_checked box23068_14_gram3_checked

def box23068_14_gram115 : Tree 12 := .split 5 0xb7968051b96061b585b1 0 5 (177104068583975) box23068_14_gram116 box23068_14_gram123
private theorem box23068_14_gram115_checked : box23068_14_gram115.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram114_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram115_run box23068_14_gram115_left_eq box23068_14_gram115_right_eq box23068_14_gram116_checked box23068_14_gram123_checked

def box23068_14_gram114 : Tree 12 := .split 10 0x605265106052651061b5605265b061b0b0517150 1 11 (97752705580321) box23068_14_gram115 box23068_14_gram134
private theorem box23068_14_gram114_checked : box23068_14_gram114.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram113_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram114_run box23068_14_gram114_left_eq box23068_14_gram114_right_eq box23068_14_gram115_checked box23068_14_gram134_checked

def box23068_14_gram146 : Tree 12 := .split 2 0x805185b1 0 5 (198587637356329) box23068_14_gram147 box23068_14_gram156
private theorem box23068_14_gram146_checked : box23068_14_gram146.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram145_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram146_run box23068_14_gram146_left_eq box23068_14_gram146_right_eq box23068_14_gram147_checked box23068_14_gram156_checked

def box23068_14_gram145 : Tree 12 := .split 2 0xb7817150 1 11 (97752705580321) box23068_14_gram146 box23068_14_gram163
private theorem box23068_14_gram145_checked : box23068_14_gram145.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram113_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram145_run box23068_14_gram145_left_eq box23068_14_gram145_right_eq box23068_14_gram146_checked box23068_14_gram163_checked

def box23068_14_gram113 : Tree 12 := .split 0 0x0 0 5 (187845852970152) box23068_14_gram114 box23068_14_gram145
private theorem box23068_14_gram113_checked : box23068_14_gram113.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram113_run box23068_14_gram113_left_eq box23068_14_gram113_right_eq box23068_14_gram114_checked box23068_14_gram145_checked

def box23068_14_gram112 : Tree 12 := .split 0 0x0 1 11 (111102632447130) box23068_14_gram113 box23068_14_gram178
private theorem box23068_14_gram112_checked : box23068_14_gram112.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram110_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram112_run box23068_14_gram112_left_eq box23068_14_gram112_right_eq box23068_14_gram113_checked box23068_14_gram178_checked

def box23068_14_gram110 : Tree 12 := .split 16 0x5021213032102153213071203210215321303210215370322130321021532130 0 5 (166362284197799) box23068_14_gram111 box23068_14_gram112
private theorem box23068_14_gram110_checked : box23068_14_gram110.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram110_run box23068_14_gram110_left_eq box23068_14_gram110_right_eq box23068_14_gram111_checked box23068_14_gram112_checked

def box23068_14_gram0 : Tree 12 := .split 5 0xa2738273a581b4814390 1 11 (84402778713512) box23068_14_gram1 box23068_14_gram110
private theorem box23068_14_gram0_checked : box23068_14_gram0.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_start = true :=
  Tree.checkToFrom_split_eq box23068_14_gram0_run box23068_14_gram0_left_eq box23068_14_gram0_right_eq box23068_14_gram1_checked box23068_14_gram110_checked

def box23068_14 : CoherenceTree 12 := .box box23068_14_gram0

theorem box23068_14_checked : box23068_14.withAngles row23068Pattern row23068Orientation.signs row23068Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23068Pattern) (s := row23068Orientation.signs) (cuts := row23068Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23068_14_gram0)
    box23068_14_start_eq box23068_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
