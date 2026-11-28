module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram3
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram26
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram59
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram82
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram117
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram157
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram177
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram207
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram232
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram253
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram313
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram361
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram384
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram425
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram471
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram490
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram511
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram541
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram568
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram612
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram624
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram639
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram664
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram677
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram687
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram727
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram764
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram787
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram805
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram830
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram860
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram876
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram911
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram935
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram979
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram1002
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram1024
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram1059
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram1071
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram1112
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram1143
public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.box17503_4_gram1168

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box17503_4_gram25 : Tree 11 := .split 1 0xa371 8 10 (-145103347932144) box17503_4_gram26 box17503_4_gram59
private theorem box17503_4_gram25_checked : box17503_4_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram25_run box17503_4_gram25_left_eq box17503_4_gram25_right_eq box17503_4_gram26_checked box17503_4_gram59_checked

def box17503_4_gram81 : Tree 11 := .split 9 0xa28582a5a28582a5a28582a5a28582a5a285 1 8 (146745554032128) box17503_4_gram82 box17503_4_gram117
private theorem box17503_4_gram81_checked : box17503_4_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram80_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram81_run box17503_4_gram81_left_eq box17503_4_gram81_right_eq box17503_4_gram82_checked box17503_4_gram117_checked

def box17503_4_gram206 : Tree 11 := .split 1 0x51a4 8 10 (-119471492268052) box17503_4_gram207 box17503_4_gram232
private theorem box17503_4_gram206_checked : box17503_4_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram176_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram206_run box17503_4_gram206_left_eq box17503_4_gram206_right_eq box17503_4_gram207_checked box17503_4_gram232_checked

def box17503_4_gram176 : Tree 11 := .split 1 0x8431 1 10 (68207780939866) box17503_4_gram177 box17503_4_gram206
private theorem box17503_4_gram176_checked : box17503_4_gram176.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram156_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram176_run box17503_4_gram176_left_eq box17503_4_gram176_right_eq box17503_4_gram177_checked box17503_4_gram206_checked

def box17503_4_gram156 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram157 box17503_4_gram176
private theorem box17503_4_gram156_checked : box17503_4_gram156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram80_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram156_run box17503_4_gram156_left_eq box17503_4_gram156_right_eq box17503_4_gram157_checked box17503_4_gram176_checked

def box17503_4_gram80 : Tree 11 := .split 0 0x0 8 10 (-145103347932144) box17503_4_gram81 box17503_4_gram156
private theorem box17503_4_gram80_checked : box17503_4_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram80_run box17503_4_gram80_left_eq box17503_4_gram80_right_eq box17503_4_gram81_checked box17503_4_gram156_checked

def box17503_4_gram24 : Tree 11 := .split 0 0x0 1 10 (42575925275774) box17503_4_gram25 box17503_4_gram80
private theorem box17503_4_gram24_checked : box17503_4_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram24_run box17503_4_gram24_left_eq box17503_4_gram24_right_eq box17503_4_gram25_checked box17503_4_gram80_checked

def box17503_4_gram2 : Tree 11 := .split 0 0x0 1 8 (97124048803928) box17503_4_gram3 box17503_4_gram24
private theorem box17503_4_gram2_checked : box17503_4_gram2.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram2_run box17503_4_gram2_left_eq box17503_4_gram2_right_eq box17503_4_gram3_checked box17503_4_gram24_checked

def box17503_4_gram1 : Tree 11 := .split 0 0x0 8 10 (-93839636603959) box17503_4_gram2 box17503_4_gram253
private theorem box17503_4_gram1_checked : box17503_4_gram1.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1_run box17503_4_gram1_left_eq box17503_4_gram1_right_eq box17503_4_gram2_checked box17503_4_gram253_checked

def box17503_4_gram360 : Tree 11 := .split 1 0xa041 8 10 (-145103347932144) box17503_4_gram361 box17503_4_gram384
private theorem box17503_4_gram360_checked : box17503_4_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram312_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram360_run box17503_4_gram360_left_eq box17503_4_gram360_right_eq box17503_4_gram361_checked box17503_4_gram384_checked

def box17503_4_gram312 : Tree 11 := .split 1 0x8731 1 10 (145103347932143) box17503_4_gram313 box17503_4_gram360
private theorem box17503_4_gram312_checked : box17503_4_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram311_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram312_run box17503_4_gram312_left_eq box17503_4_gram312_right_eq box17503_4_gram313_checked box17503_4_gram360_checked

def box17503_4_gram470 : Tree 11 := .split 2 0x82a5a285 1 10 (119471492268051) box17503_4_gram471 box17503_4_gram490
private theorem box17503_4_gram470_checked : box17503_4_gram470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram469_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram470_run box17503_4_gram470_left_eq box17503_4_gram470_right_eq box17503_4_gram471_checked box17503_4_gram490_checked

def box17503_4_gram469 : Tree 11 := .split 0 0x0 8 10 (-119471492268052) box17503_4_gram470 box17503_4_gram511
private theorem box17503_4_gram469_checked : box17503_4_gram469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram468_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram469_run box17503_4_gram469_left_eq box17503_4_gram469_right_eq box17503_4_gram470_checked box17503_4_gram511_checked

def box17503_4_gram540 : Tree 11 := .split 1 0x8431 8 10 (-119471492268052) box17503_4_gram541 box17503_4_gram568
private theorem box17503_4_gram540_checked : box17503_4_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram468_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram540_run box17503_4_gram540_left_eq box17503_4_gram540_right_eq box17503_4_gram541_checked box17503_4_gram568_checked

def box17503_4_gram468 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram469 box17503_4_gram540
private theorem box17503_4_gram468_checked : box17503_4_gram468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram424_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram468_run box17503_4_gram468_left_eq box17503_4_gram468_right_eq box17503_4_gram469_checked box17503_4_gram540_checked

def box17503_4_gram424 : Tree 11 := .split 0 0x0 8 10 (-145103347932144) box17503_4_gram425 box17503_4_gram468
private theorem box17503_4_gram424_checked : box17503_4_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram423_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram424_run box17503_4_gram424_left_eq box17503_4_gram424_right_eq box17503_4_gram425_checked box17503_4_gram468_checked

def box17503_4_gram623 : Tree 11 := .split 0 0x0 8 10 (-119471492268052) box17503_4_gram624 box17503_4_gram639
private theorem box17503_4_gram623_checked : box17503_4_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram622_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram623_run box17503_4_gram623_left_eq box17503_4_gram623_right_eq box17503_4_gram624_checked box17503_4_gram639_checked

def box17503_4_gram622 : Tree 11 := .split 0 0x0 1 10 (170735203596235) box17503_4_gram623 box17503_4_gram664
private theorem box17503_4_gram622_checked : box17503_4_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram621_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram622_run box17503_4_gram622_left_eq box17503_4_gram622_right_eq box17503_4_gram623_checked box17503_4_gram664_checked

def box17503_4_gram621 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram622 box17503_4_gram677
private theorem box17503_4_gram621_checked : box17503_4_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram611_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram621_run box17503_4_gram621_left_eq box17503_4_gram621_right_eq box17503_4_gram622_checked box17503_4_gram677_checked

def box17503_4_gram611 : Tree 11 := .split 0 0x0 8 10 (-145103347932144) box17503_4_gram612 box17503_4_gram621
private theorem box17503_4_gram611_checked : box17503_4_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram423_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram611_run box17503_4_gram611_left_eq box17503_4_gram611_right_eq box17503_4_gram612_checked box17503_4_gram621_checked

def box17503_4_gram423 : Tree 11 := .split 0 0x0 1 10 (145103347932143) box17503_4_gram424 box17503_4_gram611
private theorem box17503_4_gram423_checked : box17503_4_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram311_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram423_run box17503_4_gram423_left_eq box17503_4_gram423_right_eq box17503_4_gram424_checked box17503_4_gram611_checked

def box17503_4_gram311 : Tree 11 := .split 2 0x82a5a285 1 8 (97124048803928) box17503_4_gram312 box17503_4_gram423
private theorem box17503_4_gram311_checked : box17503_4_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram310_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram311_run box17503_4_gram311_left_eq box17503_4_gram311_right_eq box17503_4_gram312_checked box17503_4_gram423_checked

def box17503_4_gram763 : Tree 11 := .split 0 0x0 8 10 (-68207780939867) box17503_4_gram764 box17503_4_gram787
private theorem box17503_4_gram763_checked : box17503_4_gram763.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram762_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram763_run box17503_4_gram763_left_eq box17503_4_gram763_right_eq box17503_4_gram764_checked box17503_4_gram787_checked

def box17503_4_gram804 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-68207780939867) box17503_4_gram805 box17503_4_gram830
private theorem box17503_4_gram804_checked : box17503_4_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram762_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram804_run box17503_4_gram804_left_eq box17503_4_gram804_right_eq box17503_4_gram805_checked box17503_4_gram830_checked

def box17503_4_gram762 : Tree 11 := .split 1 0x8431 1 10 (119471492268051) box17503_4_gram763 box17503_4_gram804
private theorem box17503_4_gram762_checked : box17503_4_gram762.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram726_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram762_run box17503_4_gram762_left_eq box17503_4_gram762_right_eq box17503_4_gram763_checked box17503_4_gram804_checked

def box17503_4_gram726 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram727 box17503_4_gram762
private theorem box17503_4_gram726_checked : box17503_4_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram725_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram726_run box17503_4_gram726_left_eq box17503_4_gram726_right_eq box17503_4_gram727_checked box17503_4_gram762_checked

def box17503_4_gram875 : Tree 11 := .split 1 0x8431 8 10 (-16944069611683) box17503_4_gram876 box17503_4_gram911
private theorem box17503_4_gram875_checked : box17503_4_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram859_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram875_run box17503_4_gram875_left_eq box17503_4_gram875_right_eq box17503_4_gram876_checked box17503_4_gram911_checked

def box17503_4_gram859 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram860 box17503_4_gram875
private theorem box17503_4_gram859_checked : box17503_4_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram725_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram859_run box17503_4_gram859_left_eq box17503_4_gram859_right_eq box17503_4_gram860_checked box17503_4_gram875_checked

def box17503_4_gram725 : Tree 11 := .split 0 0x0 8 10 (-42575925275775) box17503_4_gram726 box17503_4_gram859
private theorem box17503_4_gram725_checked : box17503_4_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram724_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram725_run box17503_4_gram725_left_eq box17503_4_gram725_right_eq box17503_4_gram726_checked box17503_4_gram859_checked

def box17503_4_gram978 : Tree 11 := .split 1 0xa041 8 10 (-68207780939867) box17503_4_gram979 box17503_4_gram1002
private theorem box17503_4_gram978_checked : box17503_4_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram934_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram978_run box17503_4_gram978_left_eq box17503_4_gram978_right_eq box17503_4_gram979_checked box17503_4_gram1002_checked

def box17503_4_gram934 : Tree 11 := .split 0 0x0 1 10 (170735203596235) box17503_4_gram935 box17503_4_gram978
private theorem box17503_4_gram934_checked : box17503_4_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram933_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram934_run box17503_4_gram934_left_eq box17503_4_gram934_right_eq box17503_4_gram935_checked box17503_4_gram978_checked

def box17503_4_gram1023 : Tree 11 := .split 1 0x8431 1 10 (170735203596235) box17503_4_gram1024 box17503_4_gram1059
private theorem box17503_4_gram1023_checked : box17503_4_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram933_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1023_run box17503_4_gram1023_left_eq box17503_4_gram1023_right_eq box17503_4_gram1024_checked box17503_4_gram1059_checked

def box17503_4_gram933 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram934 box17503_4_gram1023
private theorem box17503_4_gram933_checked : box17503_4_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram932_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram933_run box17503_4_gram933_left_eq box17503_4_gram933_right_eq box17503_4_gram934_checked box17503_4_gram1023_checked

def box17503_4_gram1111 : Tree 11 := .split 1 0xa371 8 10 (-16944069611683) box17503_4_gram1112 box17503_4_gram1143
private theorem box17503_4_gram1111_checked : box17503_4_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1110_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1111_run box17503_4_gram1111_left_eq box17503_4_gram1111_right_eq box17503_4_gram1112_checked box17503_4_gram1143_checked

def box17503_4_gram1110 : Tree 11 := .split 0 0x0 1 10 (170735203596235) box17503_4_gram1111 box17503_4_gram1168
private theorem box17503_4_gram1110_checked : box17503_4_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1070_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1110_run box17503_4_gram1110_left_eq box17503_4_gram1110_right_eq box17503_4_gram1111_checked box17503_4_gram1168_checked

def box17503_4_gram1070 : Tree 11 := .split 0 0x0 1 8 (146745554032128) box17503_4_gram1071 box17503_4_gram1110
private theorem box17503_4_gram1070_checked : box17503_4_gram1070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram932_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1070_run box17503_4_gram1070_left_eq box17503_4_gram1070_right_eq box17503_4_gram1071_checked box17503_4_gram1110_checked

def box17503_4_gram932 : Tree 11 := .split 1 0xa041 8 10 (-42575925275775) box17503_4_gram933 box17503_4_gram1070
private theorem box17503_4_gram932_checked : box17503_4_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram724_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram932_run box17503_4_gram932_left_eq box17503_4_gram932_right_eq box17503_4_gram933_checked box17503_4_gram1070_checked

def box17503_4_gram724 : Tree 11 := .split 0 0x0 1 10 (145103347932143) box17503_4_gram725 box17503_4_gram932
private theorem box17503_4_gram724_checked : box17503_4_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram686_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram724_run box17503_4_gram724_left_eq box17503_4_gram724_right_eq box17503_4_gram725_checked box17503_4_gram932_checked

def box17503_4_gram686 : Tree 11 := .split 0 0x0 1 8 (97124048803928) box17503_4_gram687 box17503_4_gram724
private theorem box17503_4_gram686_checked : box17503_4_gram686.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram310_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram686_run box17503_4_gram686_left_eq box17503_4_gram686_right_eq box17503_4_gram687_checked box17503_4_gram724_checked

def box17503_4_gram310 : Tree 11 := .split 3 0x91a451a4a041 8 10 (-93839636603959) box17503_4_gram311 box17503_4_gram686
private theorem box17503_4_gram310_checked : box17503_4_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram310_run box17503_4_gram310_left_eq box17503_4_gram310_right_eq box17503_4_gram311_checked box17503_4_gram686_checked

def box17503_4_gram0 : Tree 11 := .split 15 0x612021303210213032102130321021303210213032102130321040312130 1 10 (93839636603959) box17503_4_gram1 box17503_4_gram310
private theorem box17503_4_gram0_checked : box17503_4_gram0.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_start = true :=
  Tree.checkToFrom_split_eq box17503_4_gram0_run box17503_4_gram0_left_eq box17503_4_gram0_right_eq box17503_4_gram1_checked box17503_4_gram310_checked

def box17503_4 : CoherenceTree 11 := .box box17503_4_gram0

theorem box17503_4_checked : box17503_4.withAngles row17503Pattern row17503Orientation.signs row17503Cuts
    (fun _ _ => false) (195937194194333, 196367059260328) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17503Pattern) (s := row17503Orientation.signs) (cuts := row17503Cuts)
    (finish := (fun _ _ => false)) (b := (195937194194333, 196367059260328)) (t := box17503_4_gram0)
    box17503_4_start_eq box17503_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
