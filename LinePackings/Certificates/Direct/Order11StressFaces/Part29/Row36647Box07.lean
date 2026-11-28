module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram6
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram16
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram31
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram54
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram69
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram79
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram98
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram119
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram128
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram157
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram182
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram191
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram220
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram241
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram254
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram281
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram298
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram337
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram358
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram385
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram417
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram425
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram454
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram475
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram483
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram504
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram515
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram546
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram555
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.box36647_7_gram574

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_7_gram15 : Tree 11 := .split 0 0x0 4 5 (20257553397646) box36647_7_gram16 box36647_7_gram31
private theorem box36647_7_gram15_checked : box36647_7_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram15_run box36647_7_gram15_left_eq box36647_7_gram15_right_eq box36647_7_gram16_checked box36647_7_gram31_checked

def box36647_7_gram5 : Tree 11 := .split 5 0x61949154a49686949564 5 6 (45600282120599) box36647_7_gram6 box36647_7_gram15
private theorem box36647_7_gram5_checked : box36647_7_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram5_run box36647_7_gram5_left_eq box36647_7_gram5_right_eq box36647_7_gram6_checked box36647_7_gram15_checked

def box36647_7_gram4 : Tree 11 := .split 0 0x0 4 6 (-146971197012410) box36647_7_gram5 box36647_7_gram54
private theorem box36647_7_gram4_checked : box36647_7_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram4_run box36647_7_gram4_left_eq box36647_7_gram4_right_eq box36647_7_gram5_checked box36647_7_gram54_checked

def box36647_7_gram78 : Tree 11 := .split 0 0x0 4 5 (70943010843551) box36647_7_gram79 box36647_7_gram98
private theorem box36647_7_gram78_checked : box36647_7_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram68_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram78_run box36647_7_gram78_left_eq box36647_7_gram78_right_eq box36647_7_gram79_checked box36647_7_gram98_checked

def box36647_7_gram68 : Tree 11 := .split 1 0xa496 5 6 (45600282120599) box36647_7_gram69 box36647_7_gram78
private theorem box36647_7_gram68_checked : box36647_7_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram68_run box36647_7_gram68_left_eq box36647_7_gram68_right_eq box36647_7_gram69_checked box36647_7_gram78_checked

def box36647_7_gram67 : Tree 11 := .split 0 0x0 4 6 (-146971197012410) box36647_7_gram68 box36647_7_gram119
private theorem box36647_7_gram67_checked : box36647_7_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram67_run box36647_7_gram67_left_eq box36647_7_gram67_right_eq box36647_7_gram68_checked box36647_7_gram119_checked

def box36647_7_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (45600282120599) box36647_7_gram4 box36647_7_gram67
private theorem box36647_7_gram3_checked : box36647_7_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram3_run box36647_7_gram3_left_eq box36647_7_gram3_right_eq box36647_7_gram4_checked box36647_7_gram67_checked

def box36647_7_gram127 : Tree 11 := .split 2 0xa4968694 4 5 (20257553397646) box36647_7_gram128 box36647_7_gram157
private theorem box36647_7_gram127_checked : box36647_7_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram126_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram127_run box36647_7_gram127_left_eq box36647_7_gram127_right_eq box36647_7_gram128_checked box36647_7_gram157_checked

def box36647_7_gram126 : Tree 11 := .split 1 0x9154 4 6 (-146971197012410) box36647_7_gram127 box36647_7_gram182
private theorem box36647_7_gram126_checked : box36647_7_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram125_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram126_run box36647_7_gram126_left_eq box36647_7_gram126_right_eq box36647_7_gram127_checked box36647_7_gram182_checked

def box36647_7_gram190 : Tree 11 := .split 1 0xa496 4 5 (70943010843551) box36647_7_gram191 box36647_7_gram220
private theorem box36647_7_gram190_checked : box36647_7_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram189_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram190_run box36647_7_gram190_left_eq box36647_7_gram190_right_eq box36647_7_gram191_checked box36647_7_gram220_checked

def box36647_7_gram189 : Tree 11 := .split 0 0x0 4 6 (-146971197012410) box36647_7_gram190 box36647_7_gram241
private theorem box36647_7_gram189_checked : box36647_7_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram125_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram189_run box36647_7_gram189_left_eq box36647_7_gram189_right_eq box36647_7_gram190_checked box36647_7_gram241_checked

def box36647_7_gram125 : Tree 11 := .split 3 0x615221a5a265 4 5 (45600282120599) box36647_7_gram126 box36647_7_gram189
private theorem box36647_7_gram125_checked : box36647_7_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram124_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram125_run box36647_7_gram125_left_eq box36647_7_gram125_right_eq box36647_7_gram126_checked box36647_7_gram189_checked

def box36647_7_gram253 : Tree 11 := .split 4 0x21a5a26550626052 4 5 (20257553397646) box36647_7_gram254 box36647_7_gram281
private theorem box36647_7_gram253_checked : box36647_7_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram252_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram253_run box36647_7_gram253_left_eq box36647_7_gram253_right_eq box36647_7_gram254_checked box36647_7_gram281_checked

def box36647_7_gram252 : Tree 11 := .split 2 0xa4968694 5 6 (172313925735362) box36647_7_gram253 box36647_7_gram298
private theorem box36647_7_gram252_checked : box36647_7_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram251_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram252_run box36647_7_gram252_left_eq box36647_7_gram252_right_eq box36647_7_gram253_checked box36647_7_gram298_checked

def box36647_7_gram251 : Tree 11 := .split 0 0x0 4 6 (-146971197012410) box36647_7_gram252 box36647_7_gram337
private theorem box36647_7_gram251_checked : box36647_7_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram250_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram251_run box36647_7_gram251_left_eq box36647_7_gram251_right_eq box36647_7_gram252_checked box36647_7_gram337_checked

def box36647_7_gram250 : Tree 11 := .split 4 0x95a6927650627652 4 5 (45600282120599) box36647_7_gram251 box36647_7_gram358
private theorem box36647_7_gram250_checked : box36647_7_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram124_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram250_run box36647_7_gram250_left_eq box36647_7_gram250_right_eq box36647_7_gram251_checked box36647_7_gram358_checked

def box36647_7_gram124 : Tree 11 := .split 0 0x0 5 6 (146971197012409) box36647_7_gram125 box36647_7_gram250
private theorem box36647_7_gram124_checked : box36647_7_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram124_run box36647_7_gram124_left_eq box36647_7_gram124_right_eq box36647_7_gram125_checked box36647_7_gram250_checked

def box36647_7_gram2 : Tree 11 := .split 0 0x0 5 6 (96285739566504) box36647_7_gram3 box36647_7_gram124
private theorem box36647_7_gram2_checked : box36647_7_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram2_run box36647_7_gram2_left_eq box36647_7_gram2_right_eq box36647_7_gram3_checked box36647_7_gram124_checked

def box36647_7_gram1 : Tree 11 := .split 1 0x4251 4 6 (-96285739566505) box36647_7_gram2 box36647_7_gram385
private theorem box36647_7_gram1_checked : box36647_7_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram1_run box36647_7_gram1_left_eq box36647_7_gram1_right_eq box36647_7_gram2_checked box36647_7_gram385_checked

def box36647_7_gram424 : Tree 11 := .split 1 0xa265 4 5 (121628468289456) box36647_7_gram425 box36647_7_gram454
private theorem box36647_7_gram424_checked : box36647_7_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram416_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram424_run box36647_7_gram424_left_eq box36647_7_gram424_right_eq box36647_7_gram425_checked box36647_7_gram454_checked

def box36647_7_gram416 : Tree 11 := .split 1 0xa496 5 6 (45600282120599) box36647_7_gram417 box36647_7_gram424
private theorem box36647_7_gram416_checked : box36647_7_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram415_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram416_run box36647_7_gram416_left_eq box36647_7_gram416_right_eq box36647_7_gram417_checked box36647_7_gram424_checked

def box36647_7_gram415 : Tree 11 := .split 1 0x9154 4 6 (-146971197012410) box36647_7_gram416 box36647_7_gram475
private theorem box36647_7_gram415_checked : box36647_7_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram414_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram415_run box36647_7_gram415_left_eq box36647_7_gram415_right_eq box36647_7_gram416_checked box36647_7_gram475_checked

def box36647_7_gram482 : Tree 11 := .split 13 0x405150412150915471544051954150419154a451745140519541 4 6 (-146971197012410) box36647_7_gram483 box36647_7_gram504
private theorem box36647_7_gram482_checked : box36647_7_gram482.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram414_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram482_run box36647_7_gram482_left_eq box36647_7_gram482_right_eq box36647_7_gram483_checked box36647_7_gram504_checked

def box36647_7_gram414 : Tree 11 := .split 1 0x61a5 4 5 (146971197012409) box36647_7_gram415 box36647_7_gram482
private theorem box36647_7_gram414_checked : box36647_7_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram413_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram414_run box36647_7_gram414_left_eq box36647_7_gram414_right_eq box36647_7_gram415_checked box36647_7_gram482_checked

def box36647_7_gram514 : Tree 11 := .split 0 0x0 5 6 (146971197012409) box36647_7_gram515 box36647_7_gram546
private theorem box36647_7_gram514_checked : box36647_7_gram514.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram513_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram514_run box36647_7_gram514_left_eq box36647_7_gram514_right_eq box36647_7_gram515_checked box36647_7_gram546_checked

def box36647_7_gram513 : Tree 11 := .split 2 0x92767652 4 5 (146971197012409) box36647_7_gram514 box36647_7_gram555
private theorem box36647_7_gram513_checked : box36647_7_gram513.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram413_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram513_run box36647_7_gram513_left_eq box36647_7_gram513_right_eq box36647_7_gram514_checked box36647_7_gram555_checked

def box36647_7_gram413 : Tree 11 := .split 0 0x0 5 6 (96285739566504) box36647_7_gram414 box36647_7_gram513
private theorem box36647_7_gram413_checked : box36647_7_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram412_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram413_run box36647_7_gram413_left_eq box36647_7_gram413_right_eq box36647_7_gram414_checked box36647_7_gram513_checked

def box36647_7_gram412 : Tree 11 := .split 2 0xa4515041 4 6 (-96285739566505) box36647_7_gram413 box36647_7_gram574
private theorem box36647_7_gram412_checked : box36647_7_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram412_run box36647_7_gram412_left_eq box36647_7_gram412_right_eq box36647_7_gram413_checked box36647_7_gram574_checked

def box36647_7_gram0 : Tree 11 := .split 1 0x3270 4 5 (96285739566504) box36647_7_gram1 box36647_7_gram412
private theorem box36647_7_gram0_checked : box36647_7_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_start = true :=
  Tree.checkToFrom_split_eq box36647_7_gram0_run box36647_7_gram0_left_eq box36647_7_gram0_right_eq box36647_7_gram1_checked box36647_7_gram412_checked

def box36647_7 : CoherenceTree 11 := .box box36647_7_gram0

theorem box36647_7_checked : box36647_7.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (197226789392319, 197656654458315) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (197226789392319, 197656654458315)) (t := box36647_7_gram0)
    box36647_7_start_eq box36647_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
