module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram17
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram69
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram79
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram97
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram124
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram138
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram172
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram180
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram191
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram216
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram237
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram241
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram280
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram322
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram349
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram371
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram401
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram435
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram451
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram455
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram470
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram490
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram501
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram516
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram540
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram559
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram576
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram583
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram602
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram616
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram643
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram656
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram676
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram693
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram700
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram727
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram738
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram741
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram751
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram758
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram773
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram782
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram787
public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.box27686_1_gram788

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box27686_1_gram96 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram97 box27686_1_gram124
private theorem box27686_1_gram96_checked : box27686_1_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram96_run box27686_1_gram96_left_eq box27686_1_gram96_right_eq box27686_1_gram97_checked box27686_1_gram124_checked

def box27686_1_gram78 : Tree 12 := .split 0 0x0 1 7 (-156654255211450) box27686_1_gram79 box27686_1_gram96
private theorem box27686_1_gram78_checked : box27686_1_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram78_run box27686_1_gram78_left_eq box27686_1_gram78_right_eq box27686_1_gram79_checked box27686_1_gram96_checked

def box27686_1_gram68 : Tree 12 := .split 0 0x0 3 7 (-38713102795591) box27686_1_gram69 box27686_1_gram78
private theorem box27686_1_gram68_checked : box27686_1_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram68_run box27686_1_gram68_left_eq box27686_1_gram68_right_eq box27686_1_gram69_checked box27686_1_gram78_checked

def box27686_1_gram16 : Tree 12 := .split 1 0x9174 1 10 (109151191377454) box27686_1_gram17 box27686_1_gram68
private theorem box27686_1_gram16_checked : box27686_1_gram16.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram16_run box27686_1_gram16_left_eq box27686_1_gram16_right_eq box27686_1_gram17_checked box27686_1_gram68_checked

def box27686_1_gram179 : Tree 12 := .split 2 0x547175a1 3 7 (-14426060611487) box27686_1_gram180 box27686_1_gram191
private theorem box27686_1_gram179_checked : box27686_1_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram178_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram179_run box27686_1_gram179_left_eq box27686_1_gram179_right_eq box27686_1_gram180_checked box27686_1_gram191_checked

def box27686_1_gram178 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram179 box27686_1_gram216
private theorem box27686_1_gram178_checked : box27686_1_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram177_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram178_run box27686_1_gram178_left_eq box27686_1_gram178_right_eq box27686_1_gram179_checked box27686_1_gram216_checked

def box27686_1_gram177 : Tree 12 := .split 4 0x2130327070327031 1 7 (-61648127543458) box27686_1_gram178 box27686_1_gram237
private theorem box27686_1_gram177_checked : box27686_1_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram171_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram177_run box27686_1_gram177_left_eq box27686_1_gram177_right_eq box27686_1_gram178_checked box27686_1_gram237_checked

def box27686_1_gram171 : Tree 12 := .split 0 0x0 3 7 (-38713102795591) box27686_1_gram172 box27686_1_gram177
private theorem box27686_1_gram171_checked : box27686_1_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram137_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram171_run box27686_1_gram171_left_eq box27686_1_gram171_right_eq box27686_1_gram172_checked box27686_1_gram177_checked

def box27686_1_gram137 : Tree 12 := .split 0 0x0 1 10 (109151191377454) box27686_1_gram138 box27686_1_gram171
private theorem box27686_1_gram137_checked : box27686_1_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram137_run box27686_1_gram137_left_eq box27686_1_gram137_right_eq box27686_1_gram138_checked box27686_1_gram171_checked

def box27686_1_gram15 : Tree 12 := .split 0 0x0 1 7 (-109151191377454) box27686_1_gram16 box27686_1_gram137
private theorem box27686_1_gram15_checked : box27686_1_gram15.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram15_run box27686_1_gram15_left_eq box27686_1_gram15_right_eq box27686_1_gram16_checked box27686_1_gram137_checked

def box27686_1_gram1 : Tree 12 := .split 0 0x0 3 7 (-87287187163798) box27686_1_gram2 box27686_1_gram15
private theorem box27686_1_gram1_checked : box27686_1_gram1.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram1_run box27686_1_gram1_left_eq box27686_1_gram1_right_eq box27686_1_gram2_checked box27686_1_gram15_checked

def box27686_1_gram240 : Tree 12 := .split 2 0x91747531 1 10 (109151191377454) box27686_1_gram241 box27686_1_gram280
private theorem box27686_1_gram240_checked : box27686_1_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram240_run box27686_1_gram240_left_eq box27686_1_gram240_right_eq box27686_1_gram241_checked box27686_1_gram280_checked

def box27686_1_gram321 : Tree 12 := .split 0 0x0 1 7 (-61648127543458) box27686_1_gram322 box27686_1_gram349
private theorem box27686_1_gram321_checked : box27686_1_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram320_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram321_run box27686_1_gram321_left_eq box27686_1_gram321_right_eq box27686_1_gram322_checked box27686_1_gram349_checked

def box27686_1_gram454 : Tree 12 := .split 0 0x0 1 10 (85399659460456) box27686_1_gram455 box27686_1_gram470
private theorem box27686_1_gram454_checked : box27686_1_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram450_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram454_run box27686_1_gram454_left_eq box27686_1_gram454_right_eq box27686_1_gram455_checked box27686_1_gram470_checked

def box27686_1_gram450 : Tree 12 := .split 0 0x0 1 7 (-37896595626460) box27686_1_gram451 box27686_1_gram454
private theorem box27686_1_gram450_checked : box27686_1_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram434_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram450_run box27686_1_gram450_left_eq box27686_1_gram450_right_eq box27686_1_gram451_checked box27686_1_gram454_checked

def box27686_1_gram434 : Tree 12 := .split 0 0x0 3 7 (82722108124927) box27686_1_gram435 box27686_1_gram450
private theorem box27686_1_gram434_checked : box27686_1_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram434_run box27686_1_gram434_left_eq box27686_1_gram434_right_eq box27686_1_gram435_checked box27686_1_gram450_checked

def box27686_1_gram400 : Tree 12 := .split 0 0x0 1 10 (61648127543458) box27686_1_gram401 box27686_1_gram434
private theorem box27686_1_gram400_checked : box27686_1_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram370_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram400_run box27686_1_gram400_left_eq box27686_1_gram400_right_eq box27686_1_gram401_checked box27686_1_gram434_checked

def box27686_1_gram370 : Tree 12 := .split 0 0x0 1 7 (-61648127543458) box27686_1_gram371 box27686_1_gram400
private theorem box27686_1_gram370_checked : box27686_1_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram320_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram370_run box27686_1_gram370_left_eq box27686_1_gram370_right_eq box27686_1_gram371_checked box27686_1_gram400_checked

def box27686_1_gram320 : Tree 12 := .split 0 0x0 3 7 (58435065940824) box27686_1_gram321 box27686_1_gram370
private theorem box27686_1_gram320_checked : box27686_1_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram319_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram320_run box27686_1_gram320_left_eq box27686_1_gram320_right_eq box27686_1_gram321_checked box27686_1_gram370_checked

def box27686_1_gram489 : Tree 12 := .split 1 0x4375 1 7 (-85399659460456) box27686_1_gram490 box27686_1_gram501
private theorem box27686_1_gram489_checked : box27686_1_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram488_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram489_run box27686_1_gram489_left_eq box27686_1_gram489_right_eq box27686_1_gram490_checked box27686_1_gram501_checked

def box27686_1_gram488 : Tree 12 := .split 2 0x547175a1 3 7 (34148023756720) box27686_1_gram489 box27686_1_gram516
private theorem box27686_1_gram488_checked : box27686_1_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram487_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram488_run box27686_1_gram488_left_eq box27686_1_gram488_right_eq box27686_1_gram489_checked box27686_1_gram516_checked

def box27686_1_gram539 : Tree 12 := .split 5 0x437575a354a1a451a351 3 7 (34148023756720) box27686_1_gram540 box27686_1_gram559
private theorem box27686_1_gram539_checked : box27686_1_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram487_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram539_run box27686_1_gram539_left_eq box27686_1_gram539_right_eq box27686_1_gram540_checked box27686_1_gram559_checked

def box27686_1_gram487 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram488 box27686_1_gram539
private theorem box27686_1_gram487_checked : box27686_1_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram486_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram487_run box27686_1_gram487_left_eq box27686_1_gram487_right_eq box27686_1_gram488_checked box27686_1_gram539_checked

def box27686_1_gram575 : Tree 12 := .split 0 0x0 3 7 (34148023756720) box27686_1_gram576 box27686_1_gram583
private theorem box27686_1_gram575_checked : box27686_1_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram574_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram575_run box27686_1_gram575_left_eq box27686_1_gram575_right_eq box27686_1_gram576_checked box27686_1_gram583_checked

def box27686_1_gram574 : Tree 12 := .split 4 0x3270703232707031 1 10 (156654255211450) box27686_1_gram575 box27686_1_gram602
private theorem box27686_1_gram574_checked : box27686_1_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram486_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram574_run box27686_1_gram574_left_eq box27686_1_gram574_right_eq box27686_1_gram575_checked box27686_1_gram602_checked

def box27686_1_gram486 : Tree 12 := .split 0 0x0 1 7 (-61648127543458) box27686_1_gram487 box27686_1_gram574
private theorem box27686_1_gram486_checked : box27686_1_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram485_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram486_run box27686_1_gram486_left_eq box27686_1_gram486_right_eq box27686_1_gram487_checked box27686_1_gram574_checked

def box27686_1_gram615 : Tree 12 := .split 1 0x75a1 3 7 (82722108124927) box27686_1_gram616 box27686_1_gram643
private theorem box27686_1_gram615_checked : box27686_1_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram614_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram615_run box27686_1_gram615_left_eq box27686_1_gram615_right_eq box27686_1_gram616_checked box27686_1_gram643_checked

def box27686_1_gram614 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram615 box27686_1_gram656
private theorem box27686_1_gram614_checked : box27686_1_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram613_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram614_run box27686_1_gram614_left_eq box27686_1_gram614_right_eq box27686_1_gram615_checked box27686_1_gram656_checked

def box27686_1_gram675 : Tree 12 := .split 1 0x2130 1 7 (-37896595626460) box27686_1_gram676 box27686_1_gram693
private theorem box27686_1_gram675_checked : box27686_1_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram674_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram675_run box27686_1_gram675_left_eq box27686_1_gram675_right_eq box27686_1_gram676_checked box27686_1_gram693_checked

def box27686_1_gram674 : Tree 12 := .split 0 0x0 3 7 (82722108124927) box27686_1_gram675 box27686_1_gram700
private theorem box27686_1_gram674_checked : box27686_1_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram674_run box27686_1_gram674_left_eq box27686_1_gram674_right_eq box27686_1_gram675_checked box27686_1_gram700_checked

def box27686_1_gram673 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram674 box27686_1_gram727
private theorem box27686_1_gram673_checked : box27686_1_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram613_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram673_run box27686_1_gram673_left_eq box27686_1_gram673_right_eq box27686_1_gram674_checked box27686_1_gram727_checked

def box27686_1_gram613 : Tree 12 := .split 0 0x0 1 7 (-61648127543458) box27686_1_gram614 box27686_1_gram673
private theorem box27686_1_gram613_checked : box27686_1_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram485_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram613_run box27686_1_gram613_left_eq box27686_1_gram613_right_eq box27686_1_gram614_checked box27686_1_gram673_checked

def box27686_1_gram485 : Tree 12 := .split 0 0x0 3 7 (58435065940824) box27686_1_gram486 box27686_1_gram613
private theorem box27686_1_gram485_checked : box27686_1_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram319_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram485_run box27686_1_gram485_left_eq box27686_1_gram485_right_eq box27686_1_gram486_checked box27686_1_gram613_checked

def box27686_1_gram319 : Tree 12 := .split 0 0x0 1 10 (109151191377454) box27686_1_gram320 box27686_1_gram485
private theorem box27686_1_gram319_checked : box27686_1_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram239_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram319_run box27686_1_gram319_left_eq box27686_1_gram319_right_eq box27686_1_gram320_checked box27686_1_gram485_checked

def box27686_1_gram239 : Tree 12 := .split 0 0x0 1 7 (-109151191377454) box27686_1_gram240 box27686_1_gram319
private theorem box27686_1_gram239_checked : box27686_1_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram239_run box27686_1_gram239_left_eq box27686_1_gram239_right_eq box27686_1_gram240_checked box27686_1_gram319_checked

def box27686_1_gram757 : Tree 12 := .split 1 0x7031 1 10 (85399659460456) box27686_1_gram758 box27686_1_gram773
private theorem box27686_1_gram757_checked : box27686_1_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram756_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram757_run box27686_1_gram757_left_eq box27686_1_gram757_right_eq box27686_1_gram758_checked box27686_1_gram773_checked

def box27686_1_gram756 : Tree 12 := .split 1 0x8471 3 7 (131296192493134) box27686_1_gram757 box27686_1_gram782
private theorem box27686_1_gram756_checked : box27686_1_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram750_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram756_run box27686_1_gram756_left_eq box27686_1_gram756_right_eq box27686_1_gram757_checked box27686_1_gram782_checked

def box27686_1_gram750 : Tree 12 := .split 0 0x0 1 7 (-52446681616391) box27686_1_gram751 box27686_1_gram756
private theorem box27686_1_gram750_checked : box27686_1_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram740_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram750_run box27686_1_gram750_left_eq box27686_1_gram750_right_eq box27686_1_gram751_checked box27686_1_gram756_checked

def box27686_1_gram740 : Tree 12 := .split 0 0x0 1 10 (61648127543458) box27686_1_gram741 box27686_1_gram750
private theorem box27686_1_gram740_checked : box27686_1_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram739_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram740_run box27686_1_gram740_left_eq box27686_1_gram740_right_eq box27686_1_gram741_checked box27686_1_gram750_checked

def box27686_1_gram739 : Tree 12 := .split 0 0x0 3 7 (155583234677238) box27686_1_gram740 box27686_1_gram787
private theorem box27686_1_gram739_checked : box27686_1_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram737_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram739_run box27686_1_gram739_left_eq box27686_1_gram739_right_eq box27686_1_gram740_checked box27686_1_gram787_checked

def box27686_1_gram737 : Tree 12 := .split 0 0x0 1 7 (-90748299523320) box27686_1_gram738 box27686_1_gram739
private theorem box27686_1_gram737_checked : box27686_1_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram736_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram737_run box27686_1_gram737_left_eq box27686_1_gram737_right_eq box27686_1_gram738_checked box27686_1_gram739_checked

def box27686_1_gram736 : Tree 12 := .split 0 0x0 1 10 (109151191377454) box27686_1_gram737 box27686_1_gram788
private theorem box27686_1_gram736_checked : box27686_1_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram736_run box27686_1_gram736_left_eq box27686_1_gram736_right_eq box27686_1_gram737_checked box27686_1_gram788_checked

def box27686_1_gram238 : Tree 12 := .split 0 0x0 3 7 (107009150309031) box27686_1_gram239 box27686_1_gram736
private theorem box27686_1_gram238_checked : box27686_1_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram238_run box27686_1_gram238_left_eq box27686_1_gram238_right_eq box27686_1_gram239_checked box27686_1_gram736_checked

def box27686_1_gram0 : Tree 12 := .split 6 0x321021303210647243909140 3 7 (9860981572617) box27686_1_gram1 box27686_1_gram238
private theorem box27686_1_gram0_checked : box27686_1_gram0.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_start = true :=
  Tree.checkToFrom_split_eq box27686_1_gram0_run box27686_1_gram0_left_eq box27686_1_gram0_right_eq box27686_1_gram1_checked box27686_1_gram238_checked

def box27686_1 : CoherenceTree 12 := .box box27686_1_gram0

theorem box27686_1_checked : box27686_1.withAngles row27686Pattern row27686Orientation.signs row27686Cuts
    (fun _ _ => false) (203972601091980, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27686Pattern) (s := row27686Orientation.signs) (cuts := row27686Cuts)
    (finish := (fun _ _ => false)) (b := (203972601091980, 204157319045446)) (t := box27686_1_gram0)
    box27686_1_start_eq box27686_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
