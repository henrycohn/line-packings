module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram25
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram43
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram70
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram101
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box15.box14881_15_gram112

/-! # Gram checks for row 14881 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box14881_15_gram35 : Tree 12 := .split 0 0x0 3 11 (-87942233648182) box14881_15_gram36 box14881_15_gram43
private theorem box14881_15_gram35_checked : box14881_15_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram35_run box14881_15_gram35_left_eq box14881_15_gram35_right_eq box14881_15_gram36_checked box14881_15_gram43_checked

def box14881_15_gram34 : Tree 12 := .split 0 0x0 1 11 (114506546939404) box14881_15_gram35 box14881_15_gram60
private theorem box14881_15_gram34_checked : box14881_15_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram34_run box14881_15_gram34_left_eq box14881_15_gram34_right_eq box14881_15_gram35_checked box14881_15_gram60_checked

def box14881_15_gram87 : Tree 12 := .split 1 0x53b8 1 11 (117977398621390) box14881_15_gram88 box14881_15_gram101
private theorem box14881_15_gram87_checked : box14881_15_gram87.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram87_run box14881_15_gram87_left_eq box14881_15_gram87_right_eq box14881_15_gram88_checked box14881_15_gram101_checked

def box14881_15_gram86 : Tree 12 := .split 1 0x54b1 3 11 (-73735091175479) box14881_15_gram87 box14881_15_gram106
private theorem box14881_15_gram86_checked : box14881_15_gram86.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram86_run box14881_15_gram86_left_eq box14881_15_gram86_right_eq box14881_15_gram87_checked box14881_15_gram106_checked

def box14881_15_gram85 : Tree 12 := .split 1 0x51b7 1 11 (121448250303376) box14881_15_gram86 box14881_15_gram107
private theorem box14881_15_gram85_checked : box14881_15_gram85.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram85_run box14881_15_gram85_left_eq box14881_15_gram85_right_eq box14881_15_gram86_checked box14881_15_gram107_checked

def box14881_15_gram69 : Tree 12 := .split 8 0xb397b097978387b3b397978387b3b973 1 11 (114506546939404) box14881_15_gram70 box14881_15_gram85
private theorem box14881_15_gram69_checked : box14881_15_gram69.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram69_run box14881_15_gram69_left_eq box14881_15_gram69_right_eq box14881_15_gram70_checked box14881_15_gram85_checked

def box14881_15_gram33 : Tree 12 := .split 0 0x0 3 11 (-79375959093595) box14881_15_gram34 box14881_15_gram69
private theorem box14881_15_gram33_checked : box14881_15_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box14881_15_gram33_run box14881_15_gram33_left_eq box14881_15_gram33_right_eq box14881_15_gram34_checked box14881_15_gram69_checked

def box14881_15_gram32 : Tree 12 := .split 0 0x0 1 11 (128389953667348) box14881_15_gram33 box14881_15_gram112
private theorem box14881_15_gram32_checked : box14881_15_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram32_run box14881_15_gram32_left_eq box14881_15_gram32_right_eq box14881_15_gram33_checked box14881_15_gram112_checked

def box14881_15_gram24 : Tree 12 := .split 0 0x0 3 11 (-96508508202769) box14881_15_gram25 box14881_15_gram32
private theorem box14881_15_gram24_checked : box14881_15_gram24.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram24_run box14881_15_gram24_left_eq box14881_15_gram24_right_eq box14881_15_gram25_checked box14881_15_gram32_checked

def box14881_15_gram4 : Tree 12 := .split 0 0x0 1 11 (100623140211460) box14881_15_gram5 box14881_15_gram24
private theorem box14881_15_gram4_checked : box14881_15_gram4.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box14881_15_gram4_run box14881_15_gram4_left_eq box14881_15_gram4_right_eq box14881_15_gram5_checked box14881_15_gram24_checked

def box14881_15_gram0 : Tree 12 := .split 12 0xb285321082b5b2852130321082b5b28582b5948040814031 3 11 (-134238624684992) box14881_15_gram1 box14881_15_gram4
private theorem box14881_15_gram0_checked : box14881_15_gram0.checkToFrom row14881Orientation.signs (fun _ => false) box14881_15_start = true :=
  Tree.checkToFrom_split_eq box14881_15_gram0_run box14881_15_gram0_left_eq box14881_15_gram0_right_eq box14881_15_gram1_checked box14881_15_gram4_checked

def box14881_15 : CoherenceTree 12 := .box box14881_15_gram0

theorem box14881_15_checked : box14881_15.withAngles row14881Pattern row14881Orientation.signs row14881Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14881Pattern) (s := row14881Orientation.signs) (cuts := row14881Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box14881_15_gram0)
    box14881_15_start_eq box14881_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
