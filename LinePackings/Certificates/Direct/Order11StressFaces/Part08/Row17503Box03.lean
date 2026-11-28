module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram3
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram26
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram57
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram80
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram113
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram153
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram171
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram196
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram241
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram295
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram343
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram366
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram405
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram448
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram473
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram514
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram533
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram560
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram584
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram595
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram634
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram647
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram657
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram693
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram725
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram761
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram786
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram816
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram830
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram859
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram879
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram918
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram964
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram999
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram1009
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram1048
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram1077
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.box17503_3_gram1100

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box17503_3_gram25 : Tree 11 := .split 0 0x0 8 10 (-144482044541166) box17503_3_gram26 box17503_3_gram57
private theorem box17503_3_gram25_checked : box17503_3_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram25_run box17503_3_gram25_left_eq box17503_3_gram25_right_eq box17503_3_gram26_checked box17503_3_gram57_checked

def box17503_3_gram79 : Tree 11 := .split 10 0xa28582a5a28582a5a28582a5a28582a5a28584a5 1 8 (146150007504197) box17503_3_gram80 box17503_3_gram113
private theorem box17503_3_gram79_checked : box17503_3_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram78_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram79_run box17503_3_gram79_left_eq box17503_3_gram79_right_eq box17503_3_gram80_checked box17503_3_gram113_checked

def box17503_3_gram170 : Tree 11 := .split 1 0x8431 1 10 (67299320061414) box17503_3_gram171 box17503_3_gram196
private theorem box17503_3_gram170_checked : box17503_3_gram170.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram152_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram170_run box17503_3_gram170_left_eq box17503_3_gram170_right_eq box17503_3_gram171_checked box17503_3_gram196_checked

def box17503_3_gram152 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram153 box17503_3_gram170
private theorem box17503_3_gram152_checked : box17503_3_gram152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram78_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram152_run box17503_3_gram152_left_eq box17503_3_gram152_right_eq box17503_3_gram153_checked box17503_3_gram170_checked

def box17503_3_gram78 : Tree 11 := .split 0 0x0 8 10 (-144482044541166) box17503_3_gram79 box17503_3_gram152
private theorem box17503_3_gram78_checked : box17503_3_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram78_run box17503_3_gram78_left_eq box17503_3_gram78_right_eq box17503_3_gram79_checked box17503_3_gram152_checked

def box17503_3_gram24 : Tree 11 := .split 0 0x0 1 10 (41571745234831) box17503_3_gram25 box17503_3_gram78
private theorem box17503_3_gram24_checked : box17503_3_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram24_run box17503_3_gram24_left_eq box17503_3_gram24_right_eq box17503_3_gram25_checked box17503_3_gram78_checked

def box17503_3_gram2 : Tree 11 := .split 1 0x82a5 1 8 (96362820814061) box17503_3_gram3 box17503_3_gram24
private theorem box17503_3_gram2_checked : box17503_3_gram2.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram2_run box17503_3_gram2_left_eq box17503_3_gram2_right_eq box17503_3_gram3_checked box17503_3_gram24_checked

def box17503_3_gram1 : Tree 11 := .split 0 0x0 8 10 (-93026894887999) box17503_3_gram2 box17503_3_gram241
private theorem box17503_3_gram1_checked : box17503_3_gram1.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1_run box17503_3_gram1_left_eq box17503_3_gram1_right_eq box17503_3_gram2_checked box17503_3_gram241_checked

def box17503_3_gram342 : Tree 11 := .split 1 0xa041 8 10 (-144482044541166) box17503_3_gram343 box17503_3_gram366
private theorem box17503_3_gram342_checked : box17503_3_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram294_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram342_run box17503_3_gram342_left_eq box17503_3_gram342_right_eq box17503_3_gram343_checked box17503_3_gram366_checked

def box17503_3_gram294 : Tree 11 := .split 1 0x8731 1 10 (144482044541165) box17503_3_gram295 box17503_3_gram342
private theorem box17503_3_gram294_checked : box17503_3_gram294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram293_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram294_run box17503_3_gram294_left_eq box17503_3_gram294_right_eq box17503_3_gram295_checked box17503_3_gram342_checked

def box17503_3_gram447 : Tree 11 := .split 0 0x0 1 10 (118754469714581) box17503_3_gram448 box17503_3_gram473
private theorem box17503_3_gram447_checked : box17503_3_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram446_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram447_run box17503_3_gram447_left_eq box17503_3_gram447_right_eq box17503_3_gram448_checked box17503_3_gram473_checked

def box17503_3_gram513 : Tree 11 := .split 1 0xa371 8 10 (-118754469714583) box17503_3_gram514 box17503_3_gram533
private theorem box17503_3_gram513_checked : box17503_3_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram512_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram513_run box17503_3_gram513_left_eq box17503_3_gram513_right_eq box17503_3_gram514_checked box17503_3_gram533_checked

def box17503_3_gram512 : Tree 11 := .split 1 0x8431 1 10 (118754469714581) box17503_3_gram513 box17503_3_gram560
private theorem box17503_3_gram512_checked : box17503_3_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram446_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram512_run box17503_3_gram512_left_eq box17503_3_gram512_right_eq box17503_3_gram513_checked box17503_3_gram560_checked

def box17503_3_gram446 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram447 box17503_3_gram512
private theorem box17503_3_gram446_checked : box17503_3_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram404_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram446_run box17503_3_gram446_left_eq box17503_3_gram446_right_eq box17503_3_gram447_checked box17503_3_gram512_checked

def box17503_3_gram404 : Tree 11 := .split 0 0x0 8 10 (-144482044541166) box17503_3_gram405 box17503_3_gram446
private theorem box17503_3_gram404_checked : box17503_3_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram403_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram404_run box17503_3_gram404_left_eq box17503_3_gram404_right_eq box17503_3_gram405_checked box17503_3_gram446_checked

def box17503_3_gram594 : Tree 11 := .split 0 0x0 1 10 (170209619367749) box17503_3_gram595 box17503_3_gram634
private theorem box17503_3_gram594_checked : box17503_3_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram593_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram594_run box17503_3_gram594_left_eq box17503_3_gram594_right_eq box17503_3_gram595_checked box17503_3_gram634_checked

def box17503_3_gram593 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram594 box17503_3_gram647
private theorem box17503_3_gram593_checked : box17503_3_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram583_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram593_run box17503_3_gram593_left_eq box17503_3_gram593_right_eq box17503_3_gram594_checked box17503_3_gram647_checked

def box17503_3_gram583 : Tree 11 := .split 0 0x0 8 10 (-144482044541166) box17503_3_gram584 box17503_3_gram593
private theorem box17503_3_gram583_checked : box17503_3_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram403_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram583_run box17503_3_gram583_left_eq box17503_3_gram583_right_eq box17503_3_gram584_checked box17503_3_gram593_checked

def box17503_3_gram403 : Tree 11 := .split 0 0x0 1 10 (144482044541165) box17503_3_gram404 box17503_3_gram583
private theorem box17503_3_gram403_checked : box17503_3_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram293_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram403_run box17503_3_gram403_left_eq box17503_3_gram403_right_eq box17503_3_gram404_checked box17503_3_gram583_checked

def box17503_3_gram293 : Tree 11 := .split 2 0x82a5a285 1 8 (96362820814061) box17503_3_gram294 box17503_3_gram403
private theorem box17503_3_gram293_checked : box17503_3_gram293.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram292_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram293_run box17503_3_gram293_left_eq box17503_3_gram293_right_eq box17503_3_gram294_checked box17503_3_gram403_checked

def box17503_3_gram760 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-67299320061416) box17503_3_gram761 box17503_3_gram786
private theorem box17503_3_gram760_checked : box17503_3_gram760.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram724_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram760_run box17503_3_gram760_left_eq box17503_3_gram760_right_eq box17503_3_gram761_checked box17503_3_gram786_checked

def box17503_3_gram724 : Tree 11 := .split 1 0x8431 1 10 (118754469714581) box17503_3_gram725 box17503_3_gram760
private theorem box17503_3_gram724_checked : box17503_3_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram692_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram724_run box17503_3_gram724_left_eq box17503_3_gram724_right_eq box17503_3_gram725_checked box17503_3_gram760_checked

def box17503_3_gram692 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram693 box17503_3_gram724
private theorem box17503_3_gram692_checked : box17503_3_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram691_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram692_run box17503_3_gram692_left_eq box17503_3_gram692_right_eq box17503_3_gram693_checked box17503_3_gram724_checked

def box17503_3_gram829 : Tree 11 := .split 1 0x8431 8 10 (-15844170408248) box17503_3_gram830 box17503_3_gram859
private theorem box17503_3_gram829_checked : box17503_3_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram815_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram829_run box17503_3_gram829_left_eq box17503_3_gram829_right_eq box17503_3_gram830_checked box17503_3_gram859_checked

def box17503_3_gram815 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram816 box17503_3_gram829
private theorem box17503_3_gram815_checked : box17503_3_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram691_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram815_run box17503_3_gram815_left_eq box17503_3_gram815_right_eq box17503_3_gram816_checked box17503_3_gram829_checked

def box17503_3_gram691 : Tree 11 := .split 0 0x0 8 10 (-41571745234832) box17503_3_gram692 box17503_3_gram815
private theorem box17503_3_gram691_checked : box17503_3_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram690_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram691_run box17503_3_gram691_left_eq box17503_3_gram691_right_eq box17503_3_gram692_checked box17503_3_gram815_checked

def box17503_3_gram878 : Tree 11 := .split 0 0x0 1 10 (170209619367749) box17503_3_gram879 box17503_3_gram918
private theorem box17503_3_gram878_checked : box17503_3_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram877_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram878_run box17503_3_gram878_left_eq box17503_3_gram878_right_eq box17503_3_gram879_checked box17503_3_gram918_checked

def box17503_3_gram963 : Tree 11 := .split 1 0x8431 1 10 (170209619367749) box17503_3_gram964 box17503_3_gram999
private theorem box17503_3_gram963_checked : box17503_3_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram877_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram963_run box17503_3_gram963_left_eq box17503_3_gram963_right_eq box17503_3_gram964_checked box17503_3_gram999_checked

def box17503_3_gram877 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram878 box17503_3_gram963
private theorem box17503_3_gram877_checked : box17503_3_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram876_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram877_run box17503_3_gram877_left_eq box17503_3_gram877_right_eq box17503_3_gram878_checked box17503_3_gram963_checked

def box17503_3_gram1047 : Tree 11 := .split 0 0x0 8 10 (-15844170408248) box17503_3_gram1048 box17503_3_gram1077
private theorem box17503_3_gram1047_checked : box17503_3_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1046_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1047_run box17503_3_gram1047_left_eq box17503_3_gram1047_right_eq box17503_3_gram1048_checked box17503_3_gram1077_checked

def box17503_3_gram1046 : Tree 11 := .split 0 0x0 1 10 (170209619367749) box17503_3_gram1047 box17503_3_gram1100
private theorem box17503_3_gram1046_checked : box17503_3_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1008_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1046_run box17503_3_gram1046_left_eq box17503_3_gram1046_right_eq box17503_3_gram1047_checked box17503_3_gram1100_checked

def box17503_3_gram1008 : Tree 11 := .split 0 0x0 1 8 (146150007504197) box17503_3_gram1009 box17503_3_gram1046
private theorem box17503_3_gram1008_checked : box17503_3_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram876_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1008_run box17503_3_gram1008_left_eq box17503_3_gram1008_right_eq box17503_3_gram1009_checked box17503_3_gram1046_checked

def box17503_3_gram876 : Tree 11 := .split 1 0xa041 8 10 (-41571745234832) box17503_3_gram877 box17503_3_gram1008
private theorem box17503_3_gram876_checked : box17503_3_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram690_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram876_run box17503_3_gram876_left_eq box17503_3_gram876_right_eq box17503_3_gram877_checked box17503_3_gram1008_checked

def box17503_3_gram690 : Tree 11 := .split 0 0x0 1 10 (144482044541165) box17503_3_gram691 box17503_3_gram876
private theorem box17503_3_gram690_checked : box17503_3_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram656_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram690_run box17503_3_gram690_left_eq box17503_3_gram690_right_eq box17503_3_gram691_checked box17503_3_gram876_checked

def box17503_3_gram656 : Tree 11 := .split 0 0x0 1 8 (96362820814061) box17503_3_gram657 box17503_3_gram690
private theorem box17503_3_gram656_checked : box17503_3_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram292_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram656_run box17503_3_gram656_left_eq box17503_3_gram656_right_eq box17503_3_gram657_checked box17503_3_gram690_checked

def box17503_3_gram292 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-93026894887999) box17503_3_gram293 box17503_3_gram656
private theorem box17503_3_gram292_checked : box17503_3_gram292.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram292_run box17503_3_gram292_left_eq box17503_3_gram292_right_eq box17503_3_gram293_checked box17503_3_gram656_checked

def box17503_3_gram0 : Tree 11 := .split 13 0x6120213032102130321021303210213032102130321040312130 1 10 (93026894887998) box17503_3_gram1 box17503_3_gram292
private theorem box17503_3_gram0_checked : box17503_3_gram0.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_start = true :=
  Tree.checkToFrom_split_eq box17503_3_gram0_run box17503_3_gram0_left_eq box17503_3_gram0_right_eq box17503_3_gram1_checked box17503_3_gram292_checked

def box17503_3 : CoherenceTree 11 := .box box17503_3_gram0

theorem box17503_3_checked : box17503_3.withAngles row17503Pattern row17503Orientation.signs row17503Cuts
    (fun _ _ => false) (195507329128337, 195937194194333) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17503Pattern) (s := row17503Orientation.signs) (cuts := row17503Cuts)
    (finish := (fun _ _ => false)) (b := (195507329128337, 195937194194333)) (t := box17503_3_gram0)
    box17503_3_start_eq box17503_3_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
