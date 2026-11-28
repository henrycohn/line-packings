module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram16
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram18
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram54
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram63
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram72
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram80
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram102
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram105
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram114
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram130
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram139
public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.box23072_14_gram148

/-! # Gram checks for row 23072 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box23072_14_gram42 : Tree 12 := .split 17 0x86712130712032106052213065103210705161b021307120321061b57385b0512150 1 11 (104467474096286) box23072_14_gram43 box23072_14_gram54
private theorem box23072_14_gram42_checked : box23072_14_gram42.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram42_run box23072_14_gram42_left_eq box23072_14_gram42_right_eq box23072_14_gram43_checked box23072_14_gram54_checked

def box23072_14_gram62 : Tree 12 := .split 0 0x0 0 5 (198587637295604) box23072_14_gram63 box23072_14_gram72
private theorem box23072_14_gram62_checked : box23072_14_gram62.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram62_run box23072_14_gram62_left_eq box23072_14_gram62_right_eq box23072_14_gram63_checked box23072_14_gram72_checked

def box23072_14_gram87 : Tree 12 := .split 11 0x8021712082537032b490b9607385b051325021505310 1 11 (109873839227541) box23072_14_gram88 box23072_14_gram93
private theorem box23072_14_gram87_checked : box23072_14_gram87.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram87_run box23072_14_gram87_left_eq box23072_14_gram87_right_eq box23072_14_gram88_checked box23072_14_gram93_checked

def box23072_14_gram79 : Tree 12 := .split 4 0x651061b561b0b051 0 5 (198587637295604) box23072_14_gram80 box23072_14_gram87
private theorem box23072_14_gram79_checked : box23072_14_gram79.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram79_run box23072_14_gram79_left_eq box23072_14_gram79_right_eq box23072_14_gram80_checked box23072_14_gram87_checked

def box23072_14_gram61 : Tree 12 := .split 0 0x0 1 11 (104467474096286) box23072_14_gram62 box23072_14_gram79
private theorem box23072_14_gram61_checked : box23072_14_gram61.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram61_run box23072_14_gram61_left_eq box23072_14_gram61_right_eq box23072_14_gram62_checked box23072_14_gram79_checked

def box23072_14_gram41 : Tree 12 := .split 0 0x0 0 5 (187845852848703) box23072_14_gram42 box23072_14_gram61
private theorem box23072_14_gram41_checked : box23072_14_gram41.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram41_run box23072_14_gram41_left_eq box23072_14_gram41_right_eq box23072_14_gram42_checked box23072_14_gram61_checked

def box23072_14_gram17 : Tree 12 := .split 0 0x0 1 11 (93654743833775) box23072_14_gram18 box23072_14_gram41
private theorem box23072_14_gram17_checked : box23072_14_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram17_run box23072_14_gram17_left_eq box23072_14_gram17_right_eq box23072_14_gram18_checked box23072_14_gram41_checked

def box23072_14_gram15 : Tree 12 := .split 0 0x0 0 5 (166362283954900) box23072_14_gram16 box23072_14_gram17
private theorem box23072_14_gram15_checked : box23072_14_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram15_run box23072_14_gram15_left_eq box23072_14_gram15_right_eq box23072_14_gram16_checked box23072_14_gram17_checked

def box23072_14_gram1 : Tree 12 := .split 9 0x502121303210215321303210215321303210 1 11 (72029283308753) box23072_14_gram2 box23072_14_gram15
private theorem box23072_14_gram1_checked : box23072_14_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram1_run box23072_14_gram1_left_eq box23072_14_gram1_right_eq box23072_14_gram2_checked box23072_14_gram15_checked

def box23072_14_gram113 : Tree 12 := .split 1 0x61b5 0 5 (198587637295604) box23072_14_gram114 box23072_14_gram121
private theorem box23072_14_gram113_checked : box23072_14_gram113.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram112_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram113_run box23072_14_gram113_left_eq box23072_14_gram113_right_eq box23072_14_gram114_checked box23072_14_gram121_checked

def box23072_14_gram112 : Tree 12 := .split 4 0x61b5738565105310 1 11 (126092934621308) box23072_14_gram113 box23072_14_gram130
private theorem box23072_14_gram112_checked : box23072_14_gram112.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram104_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram112_run box23072_14_gram112_left_eq box23072_14_gram112_right_eq box23072_14_gram113_checked box23072_14_gram130_checked

def box23072_14_gram104 : Tree 12 := .split 3 0x61b061b5b051 0 5 (187845852848703) box23072_14_gram105 box23072_14_gram112
private theorem box23072_14_gram104_checked : box23072_14_gram104.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram104_run box23072_14_gram104_left_eq box23072_14_gram104_right_eq box23072_14_gram105_checked box23072_14_gram112_checked

def box23072_14_gram103 : Tree 12 := .split 0 0x0 1 11 (136905664883819) box23072_14_gram104 box23072_14_gram139
private theorem box23072_14_gram103_checked : box23072_14_gram103.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram101_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram103_run box23072_14_gram103_left_eq box23072_14_gram103_right_eq box23072_14_gram104_checked box23072_14_gram139_checked

def box23072_14_gram101 : Tree 12 := .split 0 0x0 0 5 (166362283954900) box23072_14_gram102 box23072_14_gram103
private theorem box23072_14_gram101_checked : box23072_14_gram101.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram101_run box23072_14_gram101_left_eq box23072_14_gram101_right_eq box23072_14_gram102_checked box23072_14_gram103_checked

def box23072_14_gram100 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (158531125408841) box23072_14_gram101 box23072_14_gram148
private theorem box23072_14_gram100_checked : box23072_14_gram100.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram100_run box23072_14_gram100_left_eq box23072_14_gram100_right_eq box23072_14_gram101_checked box23072_14_gram148_checked

def box23072_14_gram0 : Tree 12 := .split 12 0xa964a0648051502164902130321064a971852185a0622130 1 11 (115280204358797) box23072_14_gram1 box23072_14_gram100
private theorem box23072_14_gram0_checked : box23072_14_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_start = true :=
  Tree.checkToFrom_split_eq box23072_14_gram0_run box23072_14_gram0_left_eq box23072_14_gram0_right_eq box23072_14_gram1_checked box23072_14_gram100_checked

def box23072_14 : CoherenceTree 12 := .box box23072_14_gram0

theorem box23072_14_checked : box23072_14.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23072_14_gram0)
    box23072_14_start_eq box23072_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
