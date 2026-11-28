module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram1
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram15
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram20
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram27
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram38
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram59
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram82
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram122
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram142
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram151
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram157
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram170
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram177
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram190
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram192
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram205
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram210
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram217
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram222
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram227
public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.box30493_12_gram238

/-! # Gram checks for row 30493 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box30493_12_gram19 : Tree 12 := .split 4 0xb360b07521535032 2 3 (73948015177200) box30493_12_gram20 box30493_12_gram27
private theorem box30493_12_gram19_checked : box30493_12_gram19.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram19_run box30493_12_gram19_left_eq box30493_12_gram19_right_eq box30493_12_gram20_checked box30493_12_gram27_checked

def box30493_12_gram18 : Tree 12 := .split 1 0x7032 3 5 (-106214206428788) box30493_12_gram19 box30493_12_gram38
private theorem box30493_12_gram18_checked : box30493_12_gram18.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram18_run box30493_12_gram18_left_eq box30493_12_gram18_right_eq box30493_12_gram19_checked box30493_12_gram38_checked

def box30493_12_gram17 : Tree 12 := .split 0 0x0 2 3 (83419985915749) box30493_12_gram18 box30493_12_gram59
private theorem box30493_12_gram17_checked : box30493_12_gram17.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram17_run box30493_12_gram17_left_eq box30493_12_gram17_right_eq box30493_12_gram18_checked box30493_12_gram59_checked

def box30493_12_gram81 : Tree 12 := .split 2 0x87207032 3 5 (-83463907873266) box30493_12_gram82 box30493_12_gram95
private theorem box30493_12_gram81_checked : box30493_12_gram81.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram81_run box30493_12_gram81_left_eq box30493_12_gram81_right_eq box30493_12_gram82_checked box30493_12_gram95_checked

def box30493_12_gram106 : Tree 12 := .split 2 0x95327032 3 5 (-83463907873266) box30493_12_gram107 box30493_12_gram122
private theorem box30493_12_gram106_checked : box30493_12_gram106.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram80_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram106_run box30493_12_gram106_left_eq box30493_12_gram106_right_eq box30493_12_gram107_checked box30493_12_gram122_checked

def box30493_12_gram80 : Tree 12 := .split 0 0x0 2 3 (83419985915749) box30493_12_gram81 box30493_12_gram106
private theorem box30493_12_gram80_checked : box30493_12_gram80.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram80_run box30493_12_gram80_left_eq box30493_12_gram80_right_eq box30493_12_gram81_checked box30493_12_gram106_checked

def box30493_12_gram16 : Tree 12 := .split 0 0x0 3 5 (-94839057151027) box30493_12_gram17 box30493_12_gram80
private theorem box30493_12_gram16_checked : box30493_12_gram16.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram16_run box30493_12_gram16_left_eq box30493_12_gram16_right_eq box30493_12_gram17_checked box30493_12_gram80_checked

def box30493_12_gram14 : Tree 12 := .split 0 0x0 2 3 (64476044438652) box30493_12_gram15 box30493_12_gram16
private theorem box30493_12_gram14_checked : box30493_12_gram14.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram14_run box30493_12_gram14_left_eq box30493_12_gram14_right_eq box30493_12_gram15_checked box30493_12_gram16_checked

def box30493_12_gram141 : Tree 12 := .split 3 0x956363527032 3 5 (-60713609317743) box30493_12_gram142 box30493_12_gram151
private theorem box30493_12_gram141_checked : box30493_12_gram141.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram140_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram141_run box30493_12_gram141_left_eq box30493_12_gram141_right_eq box30493_12_gram142_checked box30493_12_gram151_checked

def box30493_12_gram156 : Tree 12 := .split 0 0x0 3 5 (-60713609317743) box30493_12_gram157 box30493_12_gram170
private theorem box30493_12_gram156_checked : box30493_12_gram156.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram140_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram156_run box30493_12_gram156_left_eq box30493_12_gram156_right_eq box30493_12_gram157_checked box30493_12_gram170_checked

def box30493_12_gram140 : Tree 12 := .split 0 0x0 2 3 (83419985915749) box30493_12_gram141 box30493_12_gram156
private theorem box30493_12_gram140_checked : box30493_12_gram140.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram139_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram140_run box30493_12_gram140_left_eq box30493_12_gram140_right_eq box30493_12_gram141_checked box30493_12_gram156_checked

def box30493_12_gram139 : Tree 12 := .split 1 0x7032 3 5 (-49338460039981) box30493_12_gram140 box30493_12_gram177
private theorem box30493_12_gram139_checked : box30493_12_gram139.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram137_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram139_run box30493_12_gram139_left_eq box30493_12_gram139_right_eq box30493_12_gram140_checked box30493_12_gram177_checked

def box30493_12_gram137 : Tree 12 := .split 0 0x0 2 3 (64476044438652) box30493_12_gram138 box30493_12_gram139
private theorem box30493_12_gram137_checked : box30493_12_gram137.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram137_run box30493_12_gram137_left_eq box30493_12_gram137_right_eq box30493_12_gram138_checked box30493_12_gram139_checked

def box30493_12_gram13 : Tree 12 := .split 0 0x0 3 5 (-72088758595504) box30493_12_gram14 box30493_12_gram137
private theorem box30493_12_gram13_checked : box30493_12_gram13.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram13_run box30493_12_gram13_left_eq box30493_12_gram13_right_eq box30493_12_gram14_checked box30493_12_gram137_checked

def box30493_12_gram191 : Tree 12 := .split 2 0x32657153 2 3 (117306281240626) box30493_12_gram192 box30493_12_gram205
private theorem box30493_12_gram191_checked : box30493_12_gram191.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram189_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram191_run box30493_12_gram191_left_eq box30493_12_gram191_right_eq box30493_12_gram192_checked box30493_12_gram205_checked

def box30493_12_gram189 : Tree 12 := .split 5 0xb3727032312032652153 3 5 (-94839057151027) box30493_12_gram190 box30493_12_gram191
private theorem box30493_12_gram189_checked : box30493_12_gram189.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram188_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram189_run box30493_12_gram189_left_eq box30493_12_gram189_right_eq box30493_12_gram190_checked box30493_12_gram191_checked

def box30493_12_gram209 : Tree 12 := .split 2 0x31202153 3 5 (-60713609317743) box30493_12_gram210 box30493_12_gram217
private theorem box30493_12_gram209_checked : box30493_12_gram209.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram208_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram209_run box30493_12_gram209_left_eq box30493_12_gram209_right_eq box30493_12_gram210_checked box30493_12_gram217_checked

def box30493_12_gram208 : Tree 12 := .split 0 0x0 2 3 (117683527578713) box30493_12_gram209 box30493_12_gram222
private theorem box30493_12_gram208_checked : box30493_12_gram208.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram207_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram208_run box30493_12_gram208_left_eq box30493_12_gram208_right_eq box30493_12_gram209_checked box30493_12_gram222_checked

def box30493_12_gram207 : Tree 12 := .split 1 0x7032 3 5 (-49338460039981) box30493_12_gram208 box30493_12_gram227
private theorem box30493_12_gram207_checked : box30493_12_gram207.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram206_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram207_run box30493_12_gram207_left_eq box30493_12_gram207_right_eq box30493_12_gram208_checked box30493_12_gram227_checked

def box30493_12_gram206 : Tree 12 := .split 0 0x0 2 3 (133003127764581) box30493_12_gram207 box30493_12_gram238
private theorem box30493_12_gram206_checked : box30493_12_gram206.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram188_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram206_run box30493_12_gram206_left_eq box30493_12_gram206_right_eq box30493_12_gram207_checked box30493_12_gram238_checked

def box30493_12_gram188 : Tree 12 := .split 3 0xb26398322130 3 5 (-72088758595504) box30493_12_gram189 box30493_12_gram206
private theorem box30493_12_gram188_checked : box30493_12_gram188.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram188_run box30493_12_gram188_left_eq box30493_12_gram188_right_eq box30493_12_gram189_checked box30493_12_gram206_checked

def box30493_12_gram12 : Tree 12 := .split 0 0x0 2 3 (102363927392846) box30493_12_gram13 box30493_12_gram188
private theorem box30493_12_gram12_checked : box30493_12_gram12.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram12_run box30493_12_gram12_left_eq box30493_12_gram12_right_eq box30493_12_gram13_checked box30493_12_gram188_checked

def box30493_12_gram0 : Tree 12 := .split 2 0xb1655061 3 5 (-117589355706549) box30493_12_gram1 box30493_12_gram12
private theorem box30493_12_gram0_checked : box30493_12_gram0.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_start = true :=
  Tree.checkToFrom_split_eq box30493_12_gram0_run box30493_12_gram0_left_eq box30493_12_gram0_right_eq box30493_12_gram1_checked box30493_12_gram12_checked

def box30493_12 : CoherenceTree 12 := .box box30493_12_gram0

theorem box30493_12_checked : box30493_12.withAngles row30493Pattern row30493Orientation.signs row30493Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30493Pattern) (s := row30493Orientation.signs) (cuts := row30493Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30493_12_gram0)
    box30493_12_start_eq box30493_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
