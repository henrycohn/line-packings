module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram2
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram77
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram92
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram111
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram158
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram196
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram220
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram249
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram264
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram295
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram342
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram347
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram380
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram425
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram432
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram444
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram485
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram524
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram527
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram567
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram600
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram627
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram651
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram676
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram708
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram730
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram739
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram772
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram801
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram860
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram891
public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.box12112_22_gram946

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box12112_22_gram91 : Tree 12 := .split 1 0x6032 3 6 (-52682235074837) box12112_22_gram92 box12112_22_gram111
private theorem box12112_22_gram91_checked : box12112_22_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram91_run box12112_22_gram91_left_eq box12112_22_gram91_right_eq box12112_22_gram92_checked box12112_22_gram111_checked

def box12112_22_gram90 : Tree 12 := .split 0 0x0 2 3 (51643355269020) box12112_22_gram91 box12112_22_gram158
private theorem box12112_22_gram90_checked : box12112_22_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram76_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram90_run box12112_22_gram90_left_eq box12112_22_gram90_right_eq box12112_22_gram91_checked box12112_22_gram158_checked

def box12112_22_gram76 : Tree 12 := .split 0 0x0 2 8 (-162374942670450) box12112_22_gram77 box12112_22_gram90
private theorem box12112_22_gram76_checked : box12112_22_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram75_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram76_run box12112_22_gram76_left_eq box12112_22_gram76_right_eq box12112_22_gram77_checked box12112_22_gram90_checked

def box12112_22_gram170 : Tree 12 := .split 0 0x0 3 6 (-5278847594277) box12112_22_gram171 box12112_22_gram196
private theorem box12112_22_gram170_checked : box12112_22_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram170_run box12112_22_gram170_left_eq box12112_22_gram170_right_eq box12112_22_gram171_checked box12112_22_gram196_checked

def box12112_22_gram219 : Tree 12 := .split 5 0x72635163516265326132 2 8 (-139583736444562) box12112_22_gram220 box12112_22_gram249
private theorem box12112_22_gram219_checked : box12112_22_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram218_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram219_run box12112_22_gram219_left_eq box12112_22_gram219_right_eq box12112_22_gram220_checked box12112_22_gram249_checked

def box12112_22_gram218 : Tree 12 := .split 1 0x2130 3 6 (-5278847594277) box12112_22_gram219 box12112_22_gram264
private theorem box12112_22_gram218_checked : box12112_22_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram218_run box12112_22_gram218_left_eq box12112_22_gram218_right_eq box12112_22_gram219_checked box12112_22_gram264_checked

def box12112_22_gram217 : Tree 12 := .split 0 0x0 2 3 (51643355269020) box12112_22_gram218 box12112_22_gram295
private theorem box12112_22_gram217_checked : box12112_22_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram217_run box12112_22_gram217_left_eq box12112_22_gram217_right_eq box12112_22_gram218_checked box12112_22_gram295_checked

def box12112_22_gram169 : Tree 12 := .split 1 0x6130 2 8 (-162401289652455) box12112_22_gram170 box12112_22_gram217
private theorem box12112_22_gram169_checked : box12112_22_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram169_run box12112_22_gram169_left_eq box12112_22_gram169_right_eq box12112_22_gram170_checked box12112_22_gram217_checked

def box12112_22_gram75 : Tree 12 := .split 1 0x6032 3 6 (-28980541334557) box12112_22_gram76 box12112_22_gram169
private theorem box12112_22_gram75_checked : box12112_22_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram74_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram75_run box12112_22_gram75_left_eq box12112_22_gram75_right_eq box12112_22_gram76_checked box12112_22_gram169_checked

def box12112_22_gram74 : Tree 12 := .split 1 0x3280 2 3 (77790740132943) box12112_22_gram75 box12112_22_gram342
private theorem box12112_22_gram74_checked : box12112_22_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram73_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram74_run box12112_22_gram74_left_eq box12112_22_gram74_right_eq box12112_22_gram75_checked box12112_22_gram342_checked

def box12112_22_gram346 : Tree 12 := .split 0 0x0 2 3 (57527428670519) box12112_22_gram347 box12112_22_gram380
private theorem box12112_22_gram346_checked : box12112_22_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram346_run box12112_22_gram346_left_eq box12112_22_gram346_right_eq box12112_22_gram347_checked box12112_22_gram380_checked

def box12112_22_gram345 : Tree 12 := .split 1 0x7263 2 8 (-71131076820884) box12112_22_gram346 box12112_22_gram425
private theorem box12112_22_gram345_checked : box12112_22_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram344_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram345_run box12112_22_gram345_left_eq box12112_22_gram345_right_eq box12112_22_gram346_checked box12112_22_gram425_checked

def box12112_22_gram443 : Tree 12 := .split 2 0x61306032 3 6 (-5278847594277) box12112_22_gram444 box12112_22_gram485
private theorem box12112_22_gram443_checked : box12112_22_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram431_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram443_run box12112_22_gram443_left_eq box12112_22_gram443_right_eq box12112_22_gram444_checked box12112_22_gram485_checked

def box12112_22_gram431 : Tree 12 := .split 0 0x0 2 3 (57527428670519) box12112_22_gram432 box12112_22_gram443
private theorem box12112_22_gram431_checked : box12112_22_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram430_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram431_run box12112_22_gram431_left_eq box12112_22_gram431_right_eq box12112_22_gram432_checked box12112_22_gram443_checked

def box12112_22_gram430 : Tree 12 := .split 1 0x6130 2 8 (-71131076820884) box12112_22_gram431 box12112_22_gram524
private theorem box12112_22_gram430_checked : box12112_22_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram344_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram430_run box12112_22_gram430_left_eq box12112_22_gram430_right_eq box12112_22_gram431_checked box12112_22_gram524_checked

def box12112_22_gram344 : Tree 12 := .split 1 0x6032 3 6 (-28980541334557) box12112_22_gram345 box12112_22_gram430
private theorem box12112_22_gram344_checked : box12112_22_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram343_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram344_run box12112_22_gram344_left_eq box12112_22_gram344_right_eq box12112_22_gram345_checked box12112_22_gram430_checked

def box12112_22_gram343 : Tree 12 := .split 1 0x4285 2 3 (89558886935940) box12112_22_gram344 box12112_22_gram527
private theorem box12112_22_gram343_checked : box12112_22_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram343_run box12112_22_gram343_left_eq box12112_22_gram343_right_eq box12112_22_gram344_checked box12112_22_gram527_checked

def box12112_22_gram73 : Tree 12 := .split 0 0x0 2 8 (-116766183236669) box12112_22_gram74 box12112_22_gram343
private theorem box12112_22_gram73_checked : box12112_22_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram1_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram73_run box12112_22_gram73_left_eq box12112_22_gram73_right_eq box12112_22_gram74_checked box12112_22_gram343_checked

def box12112_22_gram1 : Tree 12 := .split 0 0x0 3 6 (-76383928815116) box12112_22_gram2 box12112_22_gram73
private theorem box12112_22_gram1_checked : box12112_22_gram1.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram0_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram1_run box12112_22_gram1_left_eq box12112_22_gram1_right_eq box12112_22_gram2_checked box12112_22_gram73_checked

def box12112_22_gram599 : Tree 12 := .split 1 0x2130 3 6 (42124539886282) box12112_22_gram600 box12112_22_gram627
private theorem box12112_22_gram599_checked : box12112_22_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram598_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram599_run box12112_22_gram599_left_eq box12112_22_gram599_right_eq box12112_22_gram600_checked box12112_22_gram627_checked

def box12112_22_gram650 : Tree 12 := .split 2 0x72832130 3 6 (42124539886282) box12112_22_gram651 box12112_22_gram676
private theorem box12112_22_gram650_checked : box12112_22_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram598_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram650_run box12112_22_gram650_left_eq box12112_22_gram650_right_eq box12112_22_gram651_checked box12112_22_gram676_checked

def box12112_22_gram598 : Tree 12 := .split 0 0x0 2 3 (51643355269020) box12112_22_gram599 box12112_22_gram650
private theorem box12112_22_gram598_checked : box12112_22_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram566_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram598_run box12112_22_gram598_left_eq box12112_22_gram598_right_eq box12112_22_gram599_checked box12112_22_gram650_checked

def box12112_22_gram566 : Tree 12 := .split 2 0x61306032 2 8 (-162401289652455) box12112_22_gram567 box12112_22_gram598
private theorem box12112_22_gram566_checked : box12112_22_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram565_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram566_run box12112_22_gram566_left_eq box12112_22_gram566_right_eq box12112_22_gram567_checked box12112_22_gram598_checked

def box12112_22_gram729 : Tree 12 := .split 1 0x6582 2 3 (51643355269020) box12112_22_gram730 box12112_22_gram739
private theorem box12112_22_gram729_checked : box12112_22_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram707_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram729_run box12112_22_gram729_left_eq box12112_22_gram729_right_eq box12112_22_gram730_checked box12112_22_gram739_checked

def box12112_22_gram707 : Tree 12 := .split 1 0x6130 2 8 (-162401289652455) box12112_22_gram708 box12112_22_gram729
private theorem box12112_22_gram707_checked : box12112_22_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram565_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram707_run box12112_22_gram707_left_eq box12112_22_gram707_right_eq box12112_22_gram708_checked box12112_22_gram729_checked

def box12112_22_gram565 : Tree 12 := .split 0 0x0 3 6 (65826233626562) box12112_22_gram566 box12112_22_gram707
private theorem box12112_22_gram565_checked : box12112_22_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram564_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram565_run box12112_22_gram565_left_eq box12112_22_gram565_right_eq box12112_22_gram566_checked box12112_22_gram707_checked

def box12112_22_gram564 : Tree 12 := .split 1 0x3280 2 3 (77790740132943) box12112_22_gram565 box12112_22_gram772
private theorem box12112_22_gram564_checked : box12112_22_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram563_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram564_run box12112_22_gram564_left_eq box12112_22_gram564_right_eq box12112_22_gram565_checked box12112_22_gram772_checked

def box12112_22_gram800 : Tree 12 := .split 0 0x0 3 6 (65826233626562) box12112_22_gram801 box12112_22_gram860
private theorem box12112_22_gram800_checked : box12112_22_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram799_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram800_run box12112_22_gram800_left_eq box12112_22_gram800_right_eq box12112_22_gram801_checked box12112_22_gram860_checked

def box12112_22_gram799 : Tree 12 := .split 1 0x4285 2 3 (89728930153821) box12112_22_gram800 box12112_22_gram891
private theorem box12112_22_gram799_checked : box12112_22_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram563_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram799_run box12112_22_gram799_left_eq box12112_22_gram799_right_eq box12112_22_gram800_checked box12112_22_gram891_checked

def box12112_22_gram563 : Tree 12 := .split 1 0x8673 2 8 (-116766183236669) box12112_22_gram564 box12112_22_gram799
private theorem box12112_22_gram563_checked : box12112_22_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram562_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram563_run box12112_22_gram563_left_eq box12112_22_gram563_right_eq box12112_22_gram564_checked box12112_22_gram799_checked

def box12112_22_gram562 : Tree 12 := .split 0 0x0 3 6 (113229621107121) box12112_22_gram563 box12112_22_gram946
private theorem box12112_22_gram562_checked : box12112_22_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram0_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram562_run box12112_22_gram562_left_eq box12112_22_gram562_right_eq box12112_22_gram563_checked box12112_22_gram946_checked

def box12112_22_gram0 : Tree 12 := .split 5 0x3210b387b89740316320 3 6 (18422846146003) box12112_22_gram1 box12112_22_gram562
private theorem box12112_22_gram0_checked : box12112_22_gram0.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_start = true :=
  Tree.checkToFrom_split_eq box12112_22_gram0_run box12112_22_gram0_left_eq box12112_22_gram0_right_eq box12112_22_gram1_checked box12112_22_gram562_checked

def box12112_22 : CoherenceTree 12 := .box box12112_22_gram0

theorem box12112_22_checked : box12112_22.withAngles row12112Pattern row12112Orientation.signs row12112Cuts
    (fun _ _ => false) (207851678114774, 208036396068240) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12112Pattern) (s := row12112Orientation.signs) (cuts := row12112Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208036396068240)) (t := box12112_22_gram0)
    box12112_22_start_eq box12112_22_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
