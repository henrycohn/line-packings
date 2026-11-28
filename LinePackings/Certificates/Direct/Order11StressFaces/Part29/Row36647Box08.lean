module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram6
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram16
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram35
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram60
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram77
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram87
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram112
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram137
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram146
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram177
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram208
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram237
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram266
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram293
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram331
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram362
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram385
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram402
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram425
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram455
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram463
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram494
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram517
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram532
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram537
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram554
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram565
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram592
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram607
public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.box36647_8_gram624

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


def box36647_8_gram15 : Tree 11 := .split 1 0xa265 4 5 (21366643384856) box36647_8_gram16 box36647_8_gram35
private theorem box36647_8_gram15_checked : box36647_8_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram15_run box36647_8_gram15_left_eq box36647_8_gram15_right_eq box36647_8_gram16_checked box36647_8_gram35_checked

def box36647_8_gram5 : Tree 11 := .split 5 0x61949154a49686949564 5 6 (46612339976207) box36647_8_gram6 box36647_8_gram15
private theorem box36647_8_gram5_checked : box36647_8_gram5.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram5_run box36647_8_gram5_left_eq box36647_8_gram5_right_eq box36647_8_gram6_checked box36647_8_gram15_checked

def box36647_8_gram4 : Tree 11 := .split 0 0x0 4 6 (-147595126341609) box36647_8_gram5 box36647_8_gram60
private theorem box36647_8_gram4_checked : box36647_8_gram4.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram4_run box36647_8_gram4_left_eq box36647_8_gram4_right_eq box36647_8_gram5_checked box36647_8_gram60_checked

def box36647_8_gram86 : Tree 11 := .split 1 0xa265 4 5 (71858036567557) box36647_8_gram87 box36647_8_gram112
private theorem box36647_8_gram86_checked : box36647_8_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram76_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram86_run box36647_8_gram86_left_eq box36647_8_gram86_right_eq box36647_8_gram87_checked box36647_8_gram112_checked

def box36647_8_gram76 : Tree 11 := .split 2 0xa4968694 5 6 (46612339976207) box36647_8_gram77 box36647_8_gram86
private theorem box36647_8_gram76_checked : box36647_8_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram76_run box36647_8_gram76_left_eq box36647_8_gram76_right_eq box36647_8_gram77_checked box36647_8_gram86_checked

def box36647_8_gram75 : Tree 11 := .split 0 0x0 4 6 (-147595126341609) box36647_8_gram76 box36647_8_gram137
private theorem box36647_8_gram75_checked : box36647_8_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram75_run box36647_8_gram75_left_eq box36647_8_gram75_right_eq box36647_8_gram76_checked box36647_8_gram137_checked

def box36647_8_gram3 : Tree 11 := .split 2 0x61a5a265 4 5 (46612339976207) box36647_8_gram4 box36647_8_gram75
private theorem box36647_8_gram3_checked : box36647_8_gram3.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram3_run box36647_8_gram3_left_eq box36647_8_gram3_right_eq box36647_8_gram4_checked box36647_8_gram75_checked

def box36647_8_gram145 : Tree 11 := .split 1 0xa265 4 5 (21366643384856) box36647_8_gram146 box36647_8_gram177
private theorem box36647_8_gram145_checked : box36647_8_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram144_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram145_run box36647_8_gram145_left_eq box36647_8_gram145_right_eq box36647_8_gram146_checked box36647_8_gram177_checked

def box36647_8_gram207 : Tree 11 := .split 6 0x9041405191545062a4515041 4 6 (-172840822932960) box36647_8_gram208 box36647_8_gram237
private theorem box36647_8_gram207_checked : box36647_8_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram206_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram207_run box36647_8_gram207_left_eq box36647_8_gram207_right_eq box36647_8_gram208_checked box36647_8_gram237_checked

def box36647_8_gram206 : Tree 11 := .split 2 0x92767652 4 5 (21366643384856) box36647_8_gram207 box36647_8_gram266
private theorem box36647_8_gram206_checked : box36647_8_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram144_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram206_run box36647_8_gram206_left_eq box36647_8_gram206_right_eq box36647_8_gram207_checked box36647_8_gram266_checked

def box36647_8_gram144 : Tree 11 := .split 2 0xa4968694 5 6 (147595126341609) box36647_8_gram145 box36647_8_gram206
private theorem box36647_8_gram144_checked : box36647_8_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram143_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram144_run box36647_8_gram144_left_eq box36647_8_gram144_right_eq box36647_8_gram145_checked box36647_8_gram206_checked

def box36647_8_gram143 : Tree 11 := .split 1 0x9154 4 6 (-147595126341609) box36647_8_gram144 box36647_8_gram293
private theorem box36647_8_gram143_checked : box36647_8_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram142_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram143_run box36647_8_gram143_left_eq box36647_8_gram143_right_eq box36647_8_gram144_checked box36647_8_gram293_checked

def box36647_8_gram330 : Tree 11 := .split 0 0x0 4 5 (71858036567557) box36647_8_gram331 box36647_8_gram362
private theorem box36647_8_gram330_checked : box36647_8_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram329_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram330_run box36647_8_gram330_left_eq box36647_8_gram330_right_eq box36647_8_gram331_checked box36647_8_gram362_checked

def box36647_8_gram329 : Tree 11 := .split 1 0xa496 5 6 (147595126341609) box36647_8_gram330 box36647_8_gram385
private theorem box36647_8_gram329_checked : box36647_8_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram328_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram329_run box36647_8_gram329_left_eq box36647_8_gram329_right_eq box36647_8_gram330_checked box36647_8_gram385_checked

def box36647_8_gram328 : Tree 11 := .split 0 0x0 4 6 (-147595126341609) box36647_8_gram329 box36647_8_gram402
private theorem box36647_8_gram328_checked : box36647_8_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram142_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram328_run box36647_8_gram328_left_eq box36647_8_gram328_right_eq box36647_8_gram329_checked box36647_8_gram402_checked

def box36647_8_gram142 : Tree 11 := .split 0 0x0 4 5 (46612339976207) box36647_8_gram143 box36647_8_gram328
private theorem box36647_8_gram142_checked : box36647_8_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram142_run box36647_8_gram142_left_eq box36647_8_gram142_right_eq box36647_8_gram143_checked box36647_8_gram328_checked

def box36647_8_gram2 : Tree 11 := .split 0 0x0 5 6 (97103733158908) box36647_8_gram3 box36647_8_gram142
private theorem box36647_8_gram2_checked : box36647_8_gram2.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram2_run box36647_8_gram2_left_eq box36647_8_gram2_right_eq box36647_8_gram3_checked box36647_8_gram142_checked

def box36647_8_gram1 : Tree 11 := .split 0 0x0 4 6 (-97103733158908) box36647_8_gram2 box36647_8_gram425
private theorem box36647_8_gram1_checked : box36647_8_gram1.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram1_run box36647_8_gram1_left_eq box36647_8_gram1_right_eq box36647_8_gram2_checked box36647_8_gram425_checked

def box36647_8_gram462 : Tree 11 := .split 1 0xa265 4 5 (122349429750258) box36647_8_gram463 box36647_8_gram494
private theorem box36647_8_gram462_checked : box36647_8_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram454_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram462_run box36647_8_gram462_left_eq box36647_8_gram462_right_eq box36647_8_gram463_checked box36647_8_gram494_checked

def box36647_8_gram454 : Tree 11 := .split 1 0xa496 5 6 (46612339976207) box36647_8_gram455 box36647_8_gram462
private theorem box36647_8_gram454_checked : box36647_8_gram454.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram453_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram454_run box36647_8_gram454_left_eq box36647_8_gram454_right_eq box36647_8_gram455_checked box36647_8_gram462_checked

def box36647_8_gram453 : Tree 11 := .split 0 0x0 4 6 (-147595126341609) box36647_8_gram454 box36647_8_gram517
private theorem box36647_8_gram453_checked : box36647_8_gram453.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram452_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram453_run box36647_8_gram453_left_eq box36647_8_gram453_right_eq box36647_8_gram454_checked box36647_8_gram517_checked

def box36647_8_gram531 : Tree 11 := .split 3 0x9864a49686a4 5 6 (46612339976207) box36647_8_gram532 box36647_8_gram537
private theorem box36647_8_gram531_checked : box36647_8_gram531.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram530_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram531_run box36647_8_gram531_left_eq box36647_8_gram531_right_eq box36647_8_gram532_checked box36647_8_gram537_checked

def box36647_8_gram530 : Tree 11 := .split 6 0x2150915495415041a4514051 4 6 (-147595126341609) box36647_8_gram531 box36647_8_gram554
private theorem box36647_8_gram530_checked : box36647_8_gram530.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram452_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram530_run box36647_8_gram530_left_eq box36647_8_gram530_right_eq box36647_8_gram531_checked box36647_8_gram554_checked

def box36647_8_gram452 : Tree 11 := .split 1 0x61a5 4 5 (147595126341609) box36647_8_gram453 box36647_8_gram530
private theorem box36647_8_gram452_checked : box36647_8_gram452.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram451_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram452_run box36647_8_gram452_left_eq box36647_8_gram452_right_eq box36647_8_gram453_checked box36647_8_gram530_checked

def box36647_8_gram564 : Tree 11 := .split 0 0x0 4 6 (-147595126341609) box36647_8_gram565 box36647_8_gram592
private theorem box36647_8_gram564_checked : box36647_8_gram564.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram563_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram564_run box36647_8_gram564_left_eq box36647_8_gram564_right_eq box36647_8_gram565_checked box36647_8_gram592_checked

def box36647_8_gram563 : Tree 11 := .split 2 0x92767652 4 5 (147595126341609) box36647_8_gram564 box36647_8_gram607
private theorem box36647_8_gram563_checked : box36647_8_gram563.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram451_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram563_run box36647_8_gram563_left_eq box36647_8_gram563_right_eq box36647_8_gram564_checked box36647_8_gram607_checked

def box36647_8_gram451 : Tree 11 := .split 0 0x0 5 6 (97103733158908) box36647_8_gram452 box36647_8_gram563
private theorem box36647_8_gram451_checked : box36647_8_gram451.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram450_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram451_run box36647_8_gram451_left_eq box36647_8_gram451_right_eq box36647_8_gram452_checked box36647_8_gram563_checked

def box36647_8_gram450 : Tree 11 := .split 1 0xa451 4 6 (-97103733158908) box36647_8_gram451 box36647_8_gram624
private theorem box36647_8_gram450_checked : box36647_8_gram450.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram450_run box36647_8_gram450_left_eq box36647_8_gram450_right_eq box36647_8_gram451_checked box36647_8_gram624_checked

def box36647_8_gram0 : Tree 11 := .split 2 0x92763270 4 5 (97103733158908) box36647_8_gram1 box36647_8_gram450
private theorem box36647_8_gram0_checked : box36647_8_gram0.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_start = true :=
  Tree.checkToFrom_split_eq box36647_8_gram0_run box36647_8_gram0_left_eq box36647_8_gram0_right_eq box36647_8_gram1_checked box36647_8_gram450_checked

def box36647_8 : CoherenceTree 11 := .box box36647_8_gram0

theorem box36647_8_checked : box36647_8.withAngles row36647Pattern row36647Orientation.signs row36647Cuts
    (fun _ _ => false) (197656654458315, 198086519524310) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36647Pattern) (s := row36647Orientation.signs) (cuts := row36647Cuts)
    (finish := (fun _ _ => false)) (b := (197656654458315, 198086519524310)) (t := box36647_8_gram0)
    box36647_8_start_eq box36647_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
