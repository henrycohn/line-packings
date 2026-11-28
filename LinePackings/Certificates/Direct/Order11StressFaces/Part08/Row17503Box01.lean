module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram3
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram21
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram72
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram105
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram141
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram157
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram180
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram221
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram271
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram315
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram336
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram369
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram408
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram429
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram466
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram485
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram510
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram532
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram543
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram574
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram587
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram597
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram629
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram653
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram673
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram688
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram709
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram753
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram780
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram820
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram849
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram861
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram896
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram921
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.box17503_1_gram940

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box17503_1_gram71 : Tree 11 := .split 7 0xa28582a5a28582a5a28582a5a285 1 8 (144961716234878) box17503_1_gram72 box17503_1_gram105
private theorem box17503_1_gram71_checked : box17503_1_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram70_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram71_run box17503_1_gram71_left_eq box17503_1_gram71_right_eq box17503_1_gram72_checked box17503_1_gram105_checked

def box17503_1_gram156 : Tree 11 := .split 1 0x8431 1 10 (65487321938682) box17503_1_gram157 box17503_1_gram180
private theorem box17503_1_gram156_checked : box17503_1_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram140_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram156_run box17503_1_gram156_left_eq box17503_1_gram156_right_eq box17503_1_gram157_checked box17503_1_gram180_checked

def box17503_1_gram140 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram141 box17503_1_gram156
private theorem box17503_1_gram140_checked : box17503_1_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram70_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram140_run box17503_1_gram140_left_eq box17503_1_gram140_right_eq box17503_1_gram141_checked box17503_1_gram156_checked

def box17503_1_gram70 : Tree 11 := .split 0 0x0 8 10 (-143241407212878) box17503_1_gram71 box17503_1_gram140
private theorem box17503_1_gram70_checked : box17503_1_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram70_run box17503_1_gram70_left_eq box17503_1_gram70_right_eq box17503_1_gram71_checked box17503_1_gram140_checked

def box17503_1_gram20 : Tree 11 := .split 0 0x0 1 10 (39569293513950) box17503_1_gram21 box17503_1_gram70
private theorem box17503_1_gram20_checked : box17503_1_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram20_run box17503_1_gram20_left_eq box17503_1_gram20_right_eq box17503_1_gram21_checked box17503_1_gram70_checked

def box17503_1_gram2 : Tree 11 := .split 1 0xa285 1 8 (94845968407414) box17503_1_gram3 box17503_1_gram20
private theorem box17503_1_gram2_checked : box17503_1_gram2.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram2_run box17503_1_gram2_left_eq box17503_1_gram2_right_eq box17503_1_gram3_checked box17503_1_gram20_checked

def box17503_1_gram1 : Tree 11 := .split 0 0x0 8 10 (-91405350363414) box17503_1_gram2 box17503_1_gram221
private theorem box17503_1_gram1_checked : box17503_1_gram1.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram1_run box17503_1_gram1_left_eq box17503_1_gram1_right_eq box17503_1_gram2_checked box17503_1_gram221_checked

def box17503_1_gram314 : Tree 11 := .split 1 0xa041 8 10 (-143241407212878) box17503_1_gram315 box17503_1_gram336
private theorem box17503_1_gram314_checked : box17503_1_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram270_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram314_run box17503_1_gram314_left_eq box17503_1_gram314_right_eq box17503_1_gram315_checked box17503_1_gram336_checked

def box17503_1_gram270 : Tree 11 := .split 0 0x0 1 10 (143241407212878) box17503_1_gram271 box17503_1_gram314
private theorem box17503_1_gram270_checked : box17503_1_gram270.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram269_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram270_run box17503_1_gram270_left_eq box17503_1_gram270_right_eq box17503_1_gram271_checked box17503_1_gram314_checked

def box17503_1_gram407 : Tree 11 := .split 0 0x0 1 10 (117323378788146) box17503_1_gram408 box17503_1_gram429
private theorem box17503_1_gram407_checked : box17503_1_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram406_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram407_run box17503_1_gram407_left_eq box17503_1_gram407_right_eq box17503_1_gram408_checked box17503_1_gram429_checked

def box17503_1_gram465 : Tree 11 := .split 0 0x0 8 10 (-117323378788146) box17503_1_gram466 box17503_1_gram485
private theorem box17503_1_gram465_checked : box17503_1_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram464_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram465_run box17503_1_gram465_left_eq box17503_1_gram465_right_eq box17503_1_gram466_checked box17503_1_gram485_checked

def box17503_1_gram464 : Tree 11 := .split 1 0x8431 1 10 (117323378788146) box17503_1_gram465 box17503_1_gram510
private theorem box17503_1_gram464_checked : box17503_1_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram406_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram464_run box17503_1_gram464_left_eq box17503_1_gram464_right_eq box17503_1_gram465_checked box17503_1_gram510_checked

def box17503_1_gram406 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram407 box17503_1_gram464
private theorem box17503_1_gram406_checked : box17503_1_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram368_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram406_run box17503_1_gram406_left_eq box17503_1_gram406_right_eq box17503_1_gram407_checked box17503_1_gram464_checked

def box17503_1_gram368 : Tree 11 := .split 0 0x0 8 10 (-143241407212878) box17503_1_gram369 box17503_1_gram406
private theorem box17503_1_gram368_checked : box17503_1_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram367_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram368_run box17503_1_gram368_left_eq box17503_1_gram368_right_eq box17503_1_gram369_checked box17503_1_gram406_checked

def box17503_1_gram542 : Tree 11 := .split 0 0x0 1 10 (169159435637610) box17503_1_gram543 box17503_1_gram574
private theorem box17503_1_gram542_checked : box17503_1_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram541_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram542_run box17503_1_gram542_left_eq box17503_1_gram542_right_eq box17503_1_gram543_checked box17503_1_gram574_checked

def box17503_1_gram541 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram542 box17503_1_gram587
private theorem box17503_1_gram541_checked : box17503_1_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram531_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram541_run box17503_1_gram541_left_eq box17503_1_gram541_right_eq box17503_1_gram542_checked box17503_1_gram587_checked

def box17503_1_gram531 : Tree 11 := .split 1 0xa041 8 10 (-143241407212878) box17503_1_gram532 box17503_1_gram541
private theorem box17503_1_gram531_checked : box17503_1_gram531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram367_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram531_run box17503_1_gram531_left_eq box17503_1_gram531_right_eq box17503_1_gram532_checked box17503_1_gram541_checked

def box17503_1_gram367 : Tree 11 := .split 0 0x0 1 10 (143241407212878) box17503_1_gram368 box17503_1_gram531
private theorem box17503_1_gram367_checked : box17503_1_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram269_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram367_run box17503_1_gram367_left_eq box17503_1_gram367_right_eq box17503_1_gram368_checked box17503_1_gram531_checked

def box17503_1_gram269 : Tree 11 := .split 2 0x82a5a285 1 8 (94845968407414) box17503_1_gram270 box17503_1_gram367
private theorem box17503_1_gram269_checked : box17503_1_gram269.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram268_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram269_run box17503_1_gram269_left_eq box17503_1_gram269_right_eq box17503_1_gram270_checked box17503_1_gram367_checked

def box17503_1_gram672 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-65487321938682) box17503_1_gram673 box17503_1_gram688
private theorem box17503_1_gram672_checked : box17503_1_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram652_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram672_run box17503_1_gram672_left_eq box17503_1_gram672_right_eq box17503_1_gram673_checked box17503_1_gram688_checked

def box17503_1_gram652 : Tree 11 := .split 1 0x8431 1 10 (117323378788146) box17503_1_gram653 box17503_1_gram672
private theorem box17503_1_gram652_checked : box17503_1_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram628_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram652_run box17503_1_gram652_left_eq box17503_1_gram652_right_eq box17503_1_gram653_checked box17503_1_gram672_checked

def box17503_1_gram628 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram629 box17503_1_gram652
private theorem box17503_1_gram628_checked : box17503_1_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram627_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram628_run box17503_1_gram628_left_eq box17503_1_gram628_right_eq box17503_1_gram629_checked box17503_1_gram652_checked

def box17503_1_gram627 : Tree 11 := .split 0 0x0 8 10 (-39569293513950) box17503_1_gram628 box17503_1_gram709
private theorem box17503_1_gram627_checked : box17503_1_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram626_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram627_run box17503_1_gram627_left_eq box17503_1_gram627_right_eq box17503_1_gram628_checked box17503_1_gram709_checked

def box17503_1_gram752 : Tree 11 := .split 0 0x0 1 10 (169159435637610) box17503_1_gram753 box17503_1_gram780
private theorem box17503_1_gram752_checked : box17503_1_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram751_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram752_run box17503_1_gram752_left_eq box17503_1_gram752_right_eq box17503_1_gram753_checked box17503_1_gram780_checked

def box17503_1_gram819 : Tree 11 := .split 1 0x8431 1 10 (169159435637610) box17503_1_gram820 box17503_1_gram849
private theorem box17503_1_gram819_checked : box17503_1_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram751_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram819_run box17503_1_gram819_left_eq box17503_1_gram819_right_eq box17503_1_gram820_checked box17503_1_gram849_checked

def box17503_1_gram751 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram752 box17503_1_gram819
private theorem box17503_1_gram751_checked : box17503_1_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram750_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram751_run box17503_1_gram751_left_eq box17503_1_gram751_right_eq box17503_1_gram752_checked box17503_1_gram819_checked

def box17503_1_gram895 : Tree 11 := .split 1 0x91a4 8 10 (-13651265089218) box17503_1_gram896 box17503_1_gram921
private theorem box17503_1_gram895_checked : box17503_1_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram894_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram895_run box17503_1_gram895_left_eq box17503_1_gram895_right_eq box17503_1_gram896_checked box17503_1_gram921_checked

def box17503_1_gram894 : Tree 11 := .split 0 0x0 1 10 (169159435637610) box17503_1_gram895 box17503_1_gram940
private theorem box17503_1_gram894_checked : box17503_1_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram860_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram894_run box17503_1_gram894_left_eq box17503_1_gram894_right_eq box17503_1_gram895_checked box17503_1_gram940_checked

def box17503_1_gram860 : Tree 11 := .split 0 0x0 1 8 (144961716234878) box17503_1_gram861 box17503_1_gram894
private theorem box17503_1_gram860_checked : box17503_1_gram860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram750_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram860_run box17503_1_gram860_left_eq box17503_1_gram860_right_eq box17503_1_gram861_checked box17503_1_gram894_checked

def box17503_1_gram750 : Tree 11 := .split 1 0xa041 8 10 (-39569293513950) box17503_1_gram751 box17503_1_gram860
private theorem box17503_1_gram750_checked : box17503_1_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram626_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram750_run box17503_1_gram750_left_eq box17503_1_gram750_right_eq box17503_1_gram751_checked box17503_1_gram860_checked

def box17503_1_gram626 : Tree 11 := .split 0 0x0 1 10 (143241407212878) box17503_1_gram627 box17503_1_gram750
private theorem box17503_1_gram626_checked : box17503_1_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram596_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram626_run box17503_1_gram626_left_eq box17503_1_gram626_right_eq box17503_1_gram627_checked box17503_1_gram750_checked

def box17503_1_gram596 : Tree 11 := .split 0 0x0 1 8 (94845968407414) box17503_1_gram597 box17503_1_gram626
private theorem box17503_1_gram596_checked : box17503_1_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram268_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram596_run box17503_1_gram596_left_eq box17503_1_gram596_right_eq box17503_1_gram597_checked box17503_1_gram626_checked

def box17503_1_gram268 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-91405350363414) box17503_1_gram269 box17503_1_gram596
private theorem box17503_1_gram268_checked : box17503_1_gram268.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram268_run box17503_1_gram268_left_eq box17503_1_gram268_right_eq box17503_1_gram269_checked box17503_1_gram596_checked

def box17503_1_gram0 : Tree 11 := .split 12 0x612021303210213032102130321021303210403121303210 1 10 (91405350363414) box17503_1_gram1 box17503_1_gram268
private theorem box17503_1_gram0_checked : box17503_1_gram0.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_start = true :=
  Tree.checkToFrom_split_eq box17503_1_gram0_run box17503_1_gram0_left_eq box17503_1_gram0_right_eq box17503_1_gram1_checked box17503_1_gram268_checked

def box17503_1 : CoherenceTree 11 := .box box17503_1_gram0

theorem box17503_1_checked : box17503_1.withAngles row17503Pattern row17503Orientation.signs row17503Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17503Pattern) (s := row17503Orientation.signs) (cuts := row17503Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box17503_1_gram0)
    box17503_1_start_eq box17503_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
