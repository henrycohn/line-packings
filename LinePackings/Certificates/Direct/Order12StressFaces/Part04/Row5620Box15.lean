module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram50
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram53
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram55
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram93
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram125
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram126
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram133
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram195
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram202
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram204
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram221
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram228
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram229
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.box5620_15_gram236

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_15_gram7 : Tree 12 := .split 3 0x726383967693 7 9 (-187221046937460) box5620_15_gram8 box5620_15_gram19
private theorem box5620_15_gram7_checked : box5620_15_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram7_run box5620_15_gram7_left_eq box5620_15_gram7_right_eq box5620_15_gram8_checked box5620_15_gram19_checked

def box5620_15_gram5 : Tree 12 := .split 0 0x0 3 9 (-170071022701363) box5620_15_gram6 box5620_15_gram7
private theorem box5620_15_gram5_checked : box5620_15_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram5_run box5620_15_gram5_left_eq box5620_15_gram5_right_eq box5620_15_gram6_checked box5620_15_gram7_checked

def box5620_15_gram4 : Tree 12 := .split 0 0x0 1 9 (69752964774495) box5620_15_gram5 box5620_15_gram50
private theorem box5620_15_gram4_checked : box5620_15_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram4_run box5620_15_gram4_left_eq box5620_15_gram4_right_eq box5620_15_gram5_checked box5620_15_gram50_checked

def box5620_15_gram92 : Tree 12 := .split 0 0x0 1 9 (49814668364048) box5620_15_gram93 box5620_15_gram112
private theorem box5620_15_gram92_checked : box5620_15_gram92.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram92_run box5620_15_gram92_left_eq box5620_15_gram92_right_eq box5620_15_gram93_checked box5620_15_gram112_checked

def box5620_15_gram54 : Tree 12 := .split 1 0x8396 7 9 (-142265425513501) box5620_15_gram55 box5620_15_gram92
private theorem box5620_15_gram54_checked : box5620_15_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram52_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram54_run box5620_15_gram54_left_eq box5620_15_gram54_right_eq box5620_15_gram55_checked box5620_15_gram92_checked

def box5620_15_gram52 : Tree 12 := .split 0 0x0 3 9 (-170071022701363) box5620_15_gram53 box5620_15_gram54
private theorem box5620_15_gram52_checked : box5620_15_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram52_run box5620_15_gram52_left_eq box5620_15_gram52_right_eq box5620_15_gram53_checked box5620_15_gram54_checked

def box5620_15_gram51 : Tree 12 := .split 1 0x7263 1 9 (69752964774495) box5620_15_gram52 box5620_15_gram125
private theorem box5620_15_gram51_checked : box5620_15_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram51_run box5620_15_gram51_left_eq box5620_15_gram51_right_eq box5620_15_gram52_checked box5620_15_gram125_checked

def box5620_15_gram3 : Tree 12 := .split 1 0x9843 7 9 (-164743236225480) box5620_15_gram4 box5620_15_gram51
private theorem box5620_15_gram3_checked : box5620_15_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram3_run box5620_15_gram3_left_eq box5620_15_gram3_right_eq box5620_15_gram4_checked box5620_15_gram51_checked

def box5620_15_gram2 : Tree 12 := .split 0 0x0 3 9 (-130443187753286) box5620_15_gram3 box5620_15_gram126
private theorem box5620_15_gram2_checked : box5620_15_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram2_run box5620_15_gram2_left_eq box5620_15_gram2_right_eq box5620_15_gram3_checked box5620_15_gram126_checked

def box5620_15_gram1 : Tree 12 := .split 16 0x3210916260322130321032612130321032612130321032612130326121303210 1 9 (109629557595389) box5620_15_gram2 box5620_15_gram133
private theorem box5620_15_gram1_checked : box5620_15_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram1_run box5620_15_gram1_left_eq box5620_15_gram1_right_eq box5620_15_gram2_checked box5620_15_gram133_checked

def box5620_15_gram141 : Tree 12 := .split 0 0x0 3 9 (-150257105227325) box5620_15_gram142 box5620_15_gram151
private theorem box5620_15_gram141_checked : box5620_15_gram141.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram140_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram141_run box5620_15_gram141_left_eq box5620_15_gram141_right_eq box5620_15_gram142_checked box5620_15_gram151_checked

def box5620_15_gram140 : Tree 12 := .split 2 0x40314391 7 9 (-97309804089542) box5620_15_gram141 box5620_15_gram170
private theorem box5620_15_gram140_checked : box5620_15_gram140.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram139_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram140_run box5620_15_gram140_left_eq box5620_15_gram140_right_eq box5620_15_gram141_checked box5620_15_gram170_checked

def box5620_15_gram139 : Tree 12 := .split 5 0x71638396769391739063 1 9 (61360076819693) box5620_15_gram140 box5620_15_gram195
private theorem box5620_15_gram139_checked : box5620_15_gram139.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram137_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram139_run box5620_15_gram139_left_eq box5620_15_gram139_right_eq box5620_15_gram140_checked box5620_15_gram195_checked

def box5620_15_gram137 : Tree 12 := .split 0 0x0 3 9 (-170071022701363) box5620_15_gram138 box5620_15_gram139
private theorem box5620_15_gram137_checked : box5620_15_gram137.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram137_run box5620_15_gram137_left_eq box5620_15_gram137_right_eq box5620_15_gram138_checked box5620_15_gram139_checked

def box5620_15_gram203 : Tree 12 := .split 3 0x839676939063 7 9 (-52354182665582) box5620_15_gram204 box5620_15_gram221
private theorem box5620_15_gram203_checked : box5620_15_gram203.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram201_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram203_run box5620_15_gram203_left_eq box5620_15_gram203_right_eq box5620_15_gram204_checked box5620_15_gram221_checked

def box5620_15_gram201 : Tree 12 := .split 0 0x0 3 9 (-163975943998938) box5620_15_gram202 box5620_15_gram203
private theorem box5620_15_gram201_checked : box5620_15_gram201.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram200_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram201_run box5620_15_gram201_left_eq box5620_15_gram201_right_eq box5620_15_gram202_checked box5620_15_gram203_checked

def box5620_15_gram200 : Tree 12 := .split 3 0x937676939073 1 9 (69752964774495) box5620_15_gram201 box5620_15_gram228
private theorem box5620_15_gram200_checked : box5620_15_gram200.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram136_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram200_run box5620_15_gram200_left_eq box5620_15_gram200_right_eq box5620_15_gram201_checked box5620_15_gram228_checked

def box5620_15_gram136 : Tree 12 := .split 2 0x72639843 7 9 (-74831993377562) box5620_15_gram137 box5620_15_gram200
private theorem box5620_15_gram136_checked : box5620_15_gram136.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram136_run box5620_15_gram136_left_eq box5620_15_gram136_right_eq box5620_15_gram137_checked box5620_15_gram200_checked

def box5620_15_gram135 : Tree 12 := .split 0 0x0 3 9 (-130443187753286) box5620_15_gram136 box5620_15_gram229
private theorem box5620_15_gram135_checked : box5620_15_gram135.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram135_run box5620_15_gram135_left_eq box5620_15_gram135_right_eq box5620_15_gram136_checked box5620_15_gram229_checked

def box5620_15_gram134 : Tree 12 := .split 19 0x2130321032612130321091626032326121303210326121303210326121303210326121303210 1 9 (109629557595389) box5620_15_gram135 box5620_15_gram236
private theorem box5620_15_gram134_checked : box5620_15_gram134.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram134_run box5620_15_gram134_left_eq box5620_15_gram134_right_eq box5620_15_gram135_checked box5620_15_gram236_checked

def box5620_15_gram0 : Tree 12 := .split 5 0xa2956592326121303210 7 9 (-119787614801521) box5620_15_gram1 box5620_15_gram134
private theorem box5620_15_gram0_checked : box5620_15_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_start = true :=
  Tree.checkToFrom_split_eq box5620_15_gram0_run box5620_15_gram0_left_eq box5620_15_gram0_right_eq box5620_15_gram1_checked box5620_15_gram134_checked

def box5620_15 : CoherenceTree 12 := .box box5620_15_gram0

theorem box5620_15_checked : box5620_15.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box5620_15_gram0)
    box5620_15_start_eq box5620_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
