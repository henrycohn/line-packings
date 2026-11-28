module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram6
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram8
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram19
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram44
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram47
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram49
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram81
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram98
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram112
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram119
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram146
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram161
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram162
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.box5620_14_gram194

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box5620_14_gram7 : Tree 12 := .split 3 0x726383967693 7 9 (-186760539307032) box5620_14_gram8 box5620_14_gram19
private theorem box5620_14_gram7_checked : box5620_14_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram7_run box5620_14_gram7_left_eq box5620_14_gram7_right_eq box5620_14_gram8_checked box5620_14_gram19_checked

def box5620_14_gram5 : Tree 12 := .split 0 0x0 3 9 (-169736188707576) box5620_14_gram6 box5620_14_gram7
private theorem box5620_14_gram5_checked : box5620_14_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram5_run box5620_14_gram5_left_eq box5620_14_gram5_right_eq box5620_14_gram6_checked box5620_14_gram7_checked

def box5620_14_gram4 : Tree 12 := .split 0 0x0 1 9 (69023356678470) box5620_14_gram5 box5620_14_gram44
private theorem box5620_14_gram4_checked : box5620_14_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram4_run box5620_14_gram4_left_eq box5620_14_gram4_right_eq box5620_14_gram5_checked box5620_14_gram44_checked

def box5620_14_gram80 : Tree 12 := .split 0 0x0 1 9 (48900859468590) box5620_14_gram81 box5620_14_gram98
private theorem box5620_14_gram80_checked : box5620_14_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram80_run box5620_14_gram80_left_eq box5620_14_gram80_right_eq box5620_14_gram81_checked box5620_14_gram98_checked

def box5620_14_gram48 : Tree 12 := .split 1 0x8396 7 9 (-141622774436083) box5620_14_gram49 box5620_14_gram80
private theorem box5620_14_gram48_checked : box5620_14_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram48_run box5620_14_gram48_left_eq box5620_14_gram48_right_eq box5620_14_gram49_checked box5620_14_gram80_checked

def box5620_14_gram46 : Tree 12 := .split 0 0x0 3 9 (-169736188707576) box5620_14_gram47 box5620_14_gram48
private theorem box5620_14_gram46_checked : box5620_14_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram46_run box5620_14_gram46_left_eq box5620_14_gram46_right_eq box5620_14_gram47_checked box5620_14_gram48_checked

def box5620_14_gram45 : Tree 12 := .split 1 0x7263 1 9 (69023356678470) box5620_14_gram46 box5620_14_gram111
private theorem box5620_14_gram45_checked : box5620_14_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram45_run box5620_14_gram45_left_eq box5620_14_gram45_right_eq box5620_14_gram46_checked box5620_14_gram111_checked

def box5620_14_gram3 : Tree 12 := .split 1 0x9843 7 9 (-164191656871557) box5620_14_gram4 box5620_14_gram45
private theorem box5620_14_gram3_checked : box5620_14_gram3.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram3_run box5620_14_gram3_left_eq box5620_14_gram3_right_eq box5620_14_gram4_checked box5620_14_gram45_checked

def box5620_14_gram2 : Tree 12 := .split 0 0x0 3 9 (-130142955672645) box5620_14_gram3 box5620_14_gram112
private theorem box5620_14_gram2_checked : box5620_14_gram2.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram2_run box5620_14_gram2_left_eq box5620_14_gram2_right_eq box5620_14_gram3_checked box5620_14_gram112_checked

def box5620_14_gram1 : Tree 12 := .split 20 0x32109162213032103261213032106032326121303210326121303210326121303210326121303210 1 9 (109268351098231) box5620_14_gram2 box5620_14_gram119
private theorem box5620_14_gram1_checked : box5620_14_gram1.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram1_run box5620_14_gram1_left_eq box5620_14_gram1_right_eq box5620_14_gram2_checked box5620_14_gram119_checked

def box5620_14_gram126 : Tree 12 := .split 0 0x0 7 9 (-96485009565134) box5620_14_gram127 box5620_14_gram146
private theorem box5620_14_gram126_checked : box5620_14_gram126.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram125_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram126_run box5620_14_gram126_left_eq box5620_14_gram126_right_eq box5620_14_gram127_checked box5620_14_gram146_checked

def box5620_14_gram125 : Tree 12 := .split 2 0x83969173 1 9 (61324835932848) box5620_14_gram126 box5620_14_gram161
private theorem box5620_14_gram125_checked : box5620_14_gram125.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram123_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram125_run box5620_14_gram125_left_eq box5620_14_gram125_right_eq box5620_14_gram126_checked box5620_14_gram161_checked

def box5620_14_gram123 : Tree 12 := .split 0 0x0 3 9 (-169736188707576) box5620_14_gram124 box5620_14_gram125
private theorem box5620_14_gram123_checked : box5620_14_gram123.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram122_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram123_run box5620_14_gram123_left_eq box5620_14_gram123_right_eq box5620_14_gram124_checked box5620_14_gram125_checked

def box5620_14_gram122 : Tree 12 := .split 2 0x72639843 7 9 (-73916127129659) box5620_14_gram123 box5620_14_gram162
private theorem box5620_14_gram122_checked : box5620_14_gram122.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram121_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram122_run box5620_14_gram122_left_eq box5620_14_gram122_right_eq box5620_14_gram123_checked box5620_14_gram162_checked

def box5620_14_gram121 : Tree 12 := .split 0 0x0 3 9 (-130142955672645) box5620_14_gram122 box5620_14_gram187
private theorem box5620_14_gram121_checked : box5620_14_gram121.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram120_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram121_run box5620_14_gram121_left_eq box5620_14_gram121_right_eq box5620_14_gram122_checked box5620_14_gram187_checked

def box5620_14_gram120 : Tree 12 := .split 16 0x3210916221303210603232612130321032612130321032612130326121303210 1 9 (109268351098231) box5620_14_gram121 box5620_14_gram194
private theorem box5620_14_gram120_checked : box5620_14_gram120.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram120_run box5620_14_gram120_left_eq box5620_14_gram120_right_eq box5620_14_gram121_checked box5620_14_gram194_checked

def box5620_14_gram0 : Tree 12 := .split 3 0x2130a2956592 7 9 (-119053892000608) box5620_14_gram1 box5620_14_gram120
private theorem box5620_14_gram0_checked : box5620_14_gram0.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_start = true :=
  Tree.checkToFrom_split_eq box5620_14_gram0_run box5620_14_gram0_left_eq box5620_14_gram0_right_eq box5620_14_gram1_checked box5620_14_gram120_checked

def box5620_14 : CoherenceTree 12 := .box box5620_14_gram0

theorem box5620_14_checked : box5620_14.withAngles row5620Pattern row5620Orientation.signs row5620Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5620Pattern) (s := row5620Orientation.signs) (cuts := row5620Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5620_14_gram0)
    box5620_14_start_eq box5620_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
