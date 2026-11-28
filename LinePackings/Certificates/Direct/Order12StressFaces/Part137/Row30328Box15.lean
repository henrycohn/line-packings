module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram60
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram75
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram90
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram91
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram106
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram120
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram127
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram148
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram173
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram198
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram215
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram233
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram253
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram275
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram288
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram330
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram348
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram365
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram382
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram383
public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.box30328_15_gram398

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30328_15_gram59 : Tree 12 := .split 1 0x8073 5 7 (-163308232647400) box30328_15_gram60 box30328_15_gram75
private theorem box30328_15_gram59_checked : box30328_15_gram59.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram59_run box30328_15_gram59_left_eq box30328_15_gram59_right_eq box30328_15_gram60_checked box30328_15_gram75_checked

def box30328_15_gram58 : Tree 12 := .split 2 0x72a6a672 0 7 (160479671668762) box30328_15_gram59 box30328_15_gram90
private theorem box30328_15_gram58_checked : box30328_15_gram58.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram58_run box30328_15_gram58_left_eq box30328_15_gram58_right_eq box30328_15_gram59_checked box30328_15_gram90_checked

def box30328_15_gram56 : Tree 12 := .split 12 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a672 0 5 (67952274218334) box30328_15_gram57 box30328_15_gram58
private theorem box30328_15_gram56_checked : box30328_15_gram56.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram56_run box30328_15_gram56_left_eq box30328_15_gram56_right_eq box30328_15_gram57_checked box30328_15_gram58_checked

def box30328_15_gram55 : Tree 12 := .split 3 0x72a0a0737230 5 7 (-119873094900824) box30328_15_gram56 box30328_15_gram91
private theorem box30328_15_gram55_checked : box30328_15_gram55.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram55_run box30328_15_gram55_left_eq box30328_15_gram55_right_eq box30328_15_gram56_checked box30328_15_gram91_checked

def box30328_15_gram1 : Tree 12 := .split 0 0x0 0 7 (114215972943548) box30328_15_gram2 box30328_15_gram55
private theorem box30328_15_gram1_checked : box30328_15_gram1.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram1_run box30328_15_gram1_left_eq box30328_15_gram1_right_eq box30328_15_gram2_checked box30328_15_gram55_checked

def box30328_15_gram119 : Tree 12 := .split 4 0x3120b052a0512150 0 7 (91084123580941) box30328_15_gram120 box30328_15_gram127
private theorem box30328_15_gram119_checked : box30328_15_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram118_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram119_run box30328_15_gram119_left_eq box30328_15_gram119_right_eq box30328_15_gram120_checked box30328_15_gram127_checked

def box30328_15_gram118 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (137347822306155) box30328_15_gram119 box30328_15_gram148
private theorem box30328_15_gram118_checked : box30328_15_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram117_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram118_run box30328_15_gram118_left_eq box30328_15_gram118_right_eq box30328_15_gram119_checked box30328_15_gram148_checked

def box30328_15_gram117 : Tree 12 := .split 0 0x0 5 7 (-163308232647400) box30328_15_gram118 box30328_15_gram173
private theorem box30328_15_gram117_checked : box30328_15_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram105_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram117_run box30328_15_gram117_left_eq box30328_15_gram117_right_eq box30328_15_gram118_checked box30328_15_gram173_checked

def box30328_15_gram105 : Tree 12 := .split 0 0x0 0 7 (67952274218334) box30328_15_gram106 box30328_15_gram117
private theorem box30328_15_gram105_checked : box30328_15_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram104_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram105_run box30328_15_gram105_left_eq box30328_15_gram105_right_eq box30328_15_gram106_checked box30328_15_gram117_checked

def box30328_15_gram197 : Tree 12 := .split 0 0x0 5 7 (-163308232647400) box30328_15_gram198 box30328_15_gram215
private theorem box30328_15_gram197_checked : box30328_15_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram197_run box30328_15_gram197_left_eq box30328_15_gram197_right_eq box30328_15_gram198_checked box30328_15_gram215_checked

def box30328_15_gram274 : Tree 12 := .split 3 0x71a5a1522150 0 7 (91084123580941) box30328_15_gram275 box30328_15_gram288
private theorem box30328_15_gram274_checked : box30328_15_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram274_run box30328_15_gram274_left_eq box30328_15_gram274_right_eq box30328_15_gram275_checked box30328_15_gram288_checked

def box30328_15_gram252 : Tree 12 := .split 0 0x0 0 5 (183611521031369) box30328_15_gram253 box30328_15_gram274
private theorem box30328_15_gram252_checked : box30328_15_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram232_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram252_run box30328_15_gram252_left_eq box30328_15_gram252_right_eq box30328_15_gram253_checked box30328_15_gram274_checked

def box30328_15_gram232 : Tree 12 := .split 1 0xa073 5 7 (-163308232647400) box30328_15_gram233 box30328_15_gram252
private theorem box30328_15_gram232_checked : box30328_15_gram232.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram232_run box30328_15_gram232_left_eq box30328_15_gram232_right_eq box30328_15_gram233_checked box30328_15_gram252_checked

def box30328_15_gram196 : Tree 12 := .split 0 0x0 0 7 (67952274218334) box30328_15_gram197 box30328_15_gram232
private theorem box30328_15_gram196_checked : box30328_15_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram104_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram196_run box30328_15_gram196_left_eq box30328_15_gram196_right_eq box30328_15_gram197_checked box30328_15_gram232_checked

def box30328_15_gram104 : Tree 12 := .split 0 0x0 0 5 (160479671668762) box30328_15_gram105 box30328_15_gram196
private theorem box30328_15_gram104_checked : box30328_15_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram104_run box30328_15_gram104_left_eq box30328_15_gram104_right_eq box30328_15_gram105_checked box30328_15_gram196_checked

def box30328_15_gram103 : Tree 12 := .split 0 0x0 5 7 (-119873094900824) box30328_15_gram104 box30328_15_gram295
private theorem box30328_15_gram103_checked : box30328_15_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram103_run box30328_15_gram103_left_eq box30328_15_gram103_right_eq box30328_15_gram104_checked box30328_15_gram295_checked

def box30328_15_gram347 : Tree 12 := .split 1 0x65a7 0 5 (137347822306155) box30328_15_gram348 box30328_15_gram365
private theorem box30328_15_gram347_checked : box30328_15_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram329_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram347_run box30328_15_gram347_left_eq box30328_15_gram347_right_eq box30328_15_gram348_checked box30328_15_gram365_checked

def box30328_15_gram329 : Tree 12 := .split 1 0x8073 5 7 (-163308232647400) box30328_15_gram330 box30328_15_gram347
private theorem box30328_15_gram329_checked : box30328_15_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram329_run box30328_15_gram329_left_eq box30328_15_gram329_right_eq box30328_15_gram330_checked box30328_15_gram347_checked

def box30328_15_gram328 : Tree 12 := .split 0 0x0 0 7 (160479671668762) box30328_15_gram329 box30328_15_gram382
private theorem box30328_15_gram328_checked : box30328_15_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram327_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram328_run box30328_15_gram328_left_eq box30328_15_gram328_right_eq box30328_15_gram329_checked box30328_15_gram382_checked

def box30328_15_gram327 : Tree 12 := .split 12 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a672 0 5 (160479671668762) box30328_15_gram328 box30328_15_gram383
private theorem box30328_15_gram327_checked : box30328_15_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram326_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram327_run box30328_15_gram327_left_eq box30328_15_gram327_right_eq box30328_15_gram328_checked box30328_15_gram383_checked

def box30328_15_gram326 : Tree 12 := .split 3 0x72a0a0737230 5 7 (-119873094900824) box30328_15_gram327 box30328_15_gram398
private theorem box30328_15_gram326_checked : box30328_15_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram326_run box30328_15_gram326_left_eq box30328_15_gram326_right_eq box30328_15_gram327_checked box30328_15_gram398_checked

def box30328_15_gram102 : Tree 12 := .split 0 0x0 0 7 (114215972943548) box30328_15_gram103 box30328_15_gram326
private theorem box30328_15_gram102_checked : box30328_15_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram102_run box30328_15_gram102_left_eq box30328_15_gram102_right_eq box30328_15_gram103_checked box30328_15_gram326_checked

def box30328_15_gram0 : Tree 12 := .split 1 0x6320 0 5 (114215972943548) box30328_15_gram1 box30328_15_gram102
private theorem box30328_15_gram0_checked : box30328_15_gram0.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_start = true :=
  Tree.checkToFrom_split_eq box30328_15_gram0_run box30328_15_gram0_left_eq box30328_15_gram0_right_eq box30328_15_gram1_checked box30328_15_gram102_checked

def box30328_15 : CoherenceTree 12 := .box box30328_15_gram0

theorem box30328_15_checked : box30328_15.withAngles row30328Pattern row30328Orientation.signs row30328Cuts
    (fun _ _ => false) (206558652440509, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30328Pattern) (s := row30328Orientation.signs) (cuts := row30328Cuts)
    (finish := (fun _ _ => false)) (b := (206558652440509, 206743370393976)) (t := box30328_15_gram0)
    box30328_15_start_eq box30328_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
