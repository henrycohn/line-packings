module

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram3
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram5
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram14
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram21
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram36
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram52
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram57
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram66
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram76
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram88
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram95
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram107
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram121
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram134
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram144
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram156
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram171
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram187
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram199
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram214
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram232
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram245
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram261
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram266
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram277
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram292
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram308
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram319
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram332
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram337
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram347
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram362
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram374
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram379
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram393
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram408
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram415
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram433
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram444
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram453
public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.box21995_13_gram472

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


def box21995_13_gram13 : Tree 12 := .split 7 0x2130b7203210b251b05121505310 1 11 (60505251435460) box21995_13_gram14 box21995_13_gram21
private theorem box21995_13_gram13_checked : box21995_13_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram13_run box21995_13_gram13_left_eq box21995_13_gram13_right_eq box21995_13_gram14_checked box21995_13_gram21_checked

def box21995_13_gram12 : Tree 12 := .split 0 0x0 0 5 (187478418084601) box21995_13_gram13 box21995_13_gram36
private theorem box21995_13_gram12_checked : box21995_13_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram12_run box21995_13_gram12_left_eq box21995_13_gram12_right_eq box21995_13_gram13_checked box21995_13_gram36_checked

def box21995_13_gram4 : Tree 12 := .split 0 0x0 1 11 (49564264991083) box21995_13_gram5 box21995_13_gram12
private theorem box21995_13_gram4_checked : box21995_13_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram4_run box21995_13_gram4_left_eq box21995_13_gram4_right_eq box21995_13_gram5_checked box21995_13_gram12_checked

def box21995_13_gram2 : Tree 12 := .split 0 0x0 0 5 (165996850333630) box21995_13_gram3 box21995_13_gram4
private theorem box21995_13_gram2_checked : box21995_13_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram2_run box21995_13_gram2_left_eq box21995_13_gram2_right_eq box21995_13_gram3_checked box21995_13_gram4_checked

def box21995_13_gram56 : Tree 12 := .split 3 0xb720b251b051 0 5 (176737634209115) box21995_13_gram57 box21995_13_gram66
private theorem box21995_13_gram56_checked : box21995_13_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram56_run box21995_13_gram56_left_eq box21995_13_gram56_right_eq box21995_13_gram57_checked box21995_13_gram66_checked

def box21995_13_gram87 : Tree 12 := .split 2 0xb720b051 1 11 (87857717546404) box21995_13_gram88 box21995_13_gram95
private theorem box21995_13_gram87_checked : box21995_13_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram87_run box21995_13_gram87_left_eq box21995_13_gram87_right_eq box21995_13_gram88_checked box21995_13_gram95_checked

def box21995_13_gram75 : Tree 12 := .split 0 0x0 0 5 (176737634209115) box21995_13_gram76 box21995_13_gram87
private theorem box21995_13_gram75_checked : box21995_13_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram75_run box21995_13_gram75_left_eq box21995_13_gram75_right_eq box21995_13_gram76_checked box21995_13_gram87_checked

def box21995_13_gram55 : Tree 12 := .split 0 0x0 1 11 (82387224324215) box21995_13_gram56 box21995_13_gram75
private theorem box21995_13_gram55_checked : box21995_13_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram55_run box21995_13_gram55_left_eq box21995_13_gram55_right_eq box21995_13_gram56_checked box21995_13_gram75_checked

def box21995_13_gram120 : Tree 12 := .split 0 0x0 0 5 (198219201960087) box21995_13_gram121 box21995_13_gram134
private theorem box21995_13_gram120_checked : box21995_13_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram120_run box21995_13_gram120_left_eq box21995_13_gram120_right_eq box21995_13_gram121_checked box21995_13_gram134_checked

def box21995_13_gram106 : Tree 12 := .split 0 0x0 1 11 (82387224324215) box21995_13_gram107 box21995_13_gram120
private theorem box21995_13_gram106_checked : box21995_13_gram106.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram106_run box21995_13_gram106_left_eq box21995_13_gram106_right_eq box21995_13_gram107_checked box21995_13_gram120_checked

def box21995_13_gram54 : Tree 12 := .split 0 0x0 0 5 (187478418084601) box21995_13_gram55 box21995_13_gram106
private theorem box21995_13_gram54_checked : box21995_13_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram54_run box21995_13_gram54_left_eq box21995_13_gram54_right_eq box21995_13_gram55_checked box21995_13_gram106_checked

def box21995_13_gram155 : Tree 12 := .split 0 0x0 1 11 (98798703990782) box21995_13_gram156 box21995_13_gram171
private theorem box21995_13_gram155_checked : box21995_13_gram155.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram143_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram155_run box21995_13_gram155_left_eq box21995_13_gram155_right_eq box21995_13_gram156_checked box21995_13_gram171_checked

def box21995_13_gram143 : Tree 12 := .split 0 0x0 0 5 (176737634209115) box21995_13_gram144 box21995_13_gram155
private theorem box21995_13_gram143_checked : box21995_13_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram142_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram143_run box21995_13_gram143_left_eq box21995_13_gram143_right_eq box21995_13_gram144_checked box21995_13_gram155_checked

def box21995_13_gram198 : Tree 12 := .split 0 0x0 1 11 (109739690435160) box21995_13_gram199 box21995_13_gram214
private theorem box21995_13_gram198_checked : box21995_13_gram198.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram186_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram198_run box21995_13_gram198_left_eq box21995_13_gram198_right_eq box21995_13_gram199_checked box21995_13_gram214_checked

def box21995_13_gram186 : Tree 12 := .split 0 0x0 0 5 (176737634209115) box21995_13_gram187 box21995_13_gram198
private theorem box21995_13_gram186_checked : box21995_13_gram186.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram186_run box21995_13_gram186_left_eq box21995_13_gram186_right_eq box21995_13_gram187_checked box21995_13_gram198_checked

def box21995_13_gram142 : Tree 12 := .split 0 0x0 1 11 (104269197212971) box21995_13_gram143 box21995_13_gram186
private theorem box21995_13_gram142_checked : box21995_13_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram142_run box21995_13_gram142_left_eq box21995_13_gram142_right_eq box21995_13_gram143_checked box21995_13_gram186_checked

def box21995_13_gram231 : Tree 12 := .split 0 0x0 1 11 (98798703990782) box21995_13_gram232 box21995_13_gram245
private theorem box21995_13_gram231_checked : box21995_13_gram231.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram230_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram231_run box21995_13_gram231_left_eq box21995_13_gram231_right_eq box21995_13_gram232_checked box21995_13_gram245_checked

def box21995_13_gram260 : Tree 12 := .split 1 0x5310 1 11 (98798703990782) box21995_13_gram261 box21995_13_gram266
private theorem box21995_13_gram260_checked : box21995_13_gram260.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram230_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram260_run box21995_13_gram260_left_eq box21995_13_gram260_right_eq box21995_13_gram261_checked box21995_13_gram266_checked

def box21995_13_gram230 : Tree 12 := .split 0 0x0 0 5 (198219201960087) box21995_13_gram231 box21995_13_gram260
private theorem box21995_13_gram230_checked : box21995_13_gram230.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram229_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram230_run box21995_13_gram230_left_eq box21995_13_gram230_right_eq box21995_13_gram231_checked box21995_13_gram260_checked

def box21995_13_gram276 : Tree 12 := .split 0 0x0 1 11 (109739690435160) box21995_13_gram277 box21995_13_gram292
private theorem box21995_13_gram276_checked : box21995_13_gram276.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram275_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram276_run box21995_13_gram276_left_eq box21995_13_gram276_right_eq box21995_13_gram277_checked box21995_13_gram292_checked

def box21995_13_gram307 : Tree 12 := .split 2 0x73855310 1 11 (109739690435160) box21995_13_gram308 box21995_13_gram319
private theorem box21995_13_gram307_checked : box21995_13_gram307.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram275_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram307_run box21995_13_gram307_left_eq box21995_13_gram307_right_eq box21995_13_gram308_checked box21995_13_gram319_checked

def box21995_13_gram275 : Tree 12 := .split 0 0x0 0 5 (198219201960087) box21995_13_gram276 box21995_13_gram307
private theorem box21995_13_gram275_checked : box21995_13_gram275.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram229_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram275_run box21995_13_gram275_left_eq box21995_13_gram275_right_eq box21995_13_gram276_checked box21995_13_gram307_checked

def box21995_13_gram229 : Tree 12 := .split 0 0x0 1 11 (104269197212971) box21995_13_gram230 box21995_13_gram275
private theorem box21995_13_gram229_checked : box21995_13_gram229.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram141_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram229_run box21995_13_gram229_left_eq box21995_13_gram229_right_eq box21995_13_gram230_checked box21995_13_gram275_checked

def box21995_13_gram141 : Tree 12 := .split 0 0x0 0 5 (187478418084601) box21995_13_gram142 box21995_13_gram229
private theorem box21995_13_gram141_checked : box21995_13_gram141.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram141_run box21995_13_gram141_left_eq box21995_13_gram141_right_eq box21995_13_gram142_checked box21995_13_gram229_checked

def box21995_13_gram53 : Tree 12 := .split 0 0x0 1 11 (93328210768593) box21995_13_gram54 box21995_13_gram141
private theorem box21995_13_gram53_checked : box21995_13_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram53_run box21995_13_gram53_left_eq box21995_13_gram53_right_eq box21995_13_gram54_checked box21995_13_gram141_checked

def box21995_13_gram51 : Tree 12 := .split 0 0x0 0 5 (165996850333630) box21995_13_gram52 box21995_13_gram53
private theorem box21995_13_gram51_checked : box21995_13_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram51_run box21995_13_gram51_left_eq box21995_13_gram51_right_eq box21995_13_gram52_checked box21995_13_gram53_checked

def box21995_13_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 1 11 (71446237879838) box21995_13_gram2 box21995_13_gram51
private theorem box21995_13_gram1_checked : box21995_13_gram1.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram1_run box21995_13_gram1_left_eq box21995_13_gram1_right_eq box21995_13_gram2_checked box21995_13_gram51_checked

def box21995_13_gram346 : Tree 12 := .split 0 0x0 1 11 (120680676879537) box21995_13_gram347 box21995_13_gram362
private theorem box21995_13_gram346_checked : box21995_13_gram346.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram336_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram346_run box21995_13_gram346_left_eq box21995_13_gram346_right_eq box21995_13_gram347_checked box21995_13_gram362_checked

def box21995_13_gram336 : Tree 12 := .split 0 0x0 0 5 (176737634209115) box21995_13_gram337 box21995_13_gram346
private theorem box21995_13_gram336_checked : box21995_13_gram336.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram335_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram336_run box21995_13_gram336_left_eq box21995_13_gram336_right_eq box21995_13_gram337_checked box21995_13_gram346_checked

def box21995_13_gram373 : Tree 12 := .split 0 0x0 0 5 (176737634209115) box21995_13_gram374 box21995_13_gram379
private theorem box21995_13_gram373_checked : box21995_13_gram373.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram335_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram373_run box21995_13_gram373_left_eq box21995_13_gram373_right_eq box21995_13_gram374_checked box21995_13_gram379_checked

def box21995_13_gram335 : Tree 12 := .split 0 0x0 1 11 (126151170101726) box21995_13_gram336 box21995_13_gram373
private theorem box21995_13_gram335_checked : box21995_13_gram335.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram334_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram335_run box21995_13_gram335_left_eq box21995_13_gram335_right_eq box21995_13_gram336_checked box21995_13_gram373_checked

def box21995_13_gram392 : Tree 12 := .split 0 0x0 1 11 (120680676879537) box21995_13_gram393 box21995_13_gram408
private theorem box21995_13_gram392_checked : box21995_13_gram392.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram391_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram392_run box21995_13_gram392_left_eq box21995_13_gram392_right_eq box21995_13_gram393_checked box21995_13_gram408_checked

def box21995_13_gram391 : Tree 12 := .split 0 0x0 0 5 (198219201960087) box21995_13_gram392 box21995_13_gram415
private theorem box21995_13_gram391_checked : box21995_13_gram391.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram390_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram391_run box21995_13_gram391_left_eq box21995_13_gram391_right_eq box21995_13_gram392_checked box21995_13_gram415_checked

def box21995_13_gram432 : Tree 12 := .split 3 0x80b998b1b051 0 5 (198219201960087) box21995_13_gram433 box21995_13_gram444
private theorem box21995_13_gram432_checked : box21995_13_gram432.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram390_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram432_run box21995_13_gram432_left_eq box21995_13_gram432_right_eq box21995_13_gram433_checked box21995_13_gram444_checked

def box21995_13_gram390 : Tree 12 := .split 0 0x0 1 11 (126151170101726) box21995_13_gram391 box21995_13_gram432
private theorem box21995_13_gram390_checked : box21995_13_gram390.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram334_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram390_run box21995_13_gram390_left_eq box21995_13_gram390_right_eq box21995_13_gram391_checked box21995_13_gram432_checked

def box21995_13_gram334 : Tree 12 := .split 0 0x0 0 5 (187478418084601) box21995_13_gram335 box21995_13_gram390
private theorem box21995_13_gram334_checked : box21995_13_gram334.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram333_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram334_run box21995_13_gram334_left_eq box21995_13_gram334_right_eq box21995_13_gram335_checked box21995_13_gram390_checked

def box21995_13_gram333 : Tree 12 := .split 0 0x0 1 11 (137092156546104) box21995_13_gram334 box21995_13_gram453
private theorem box21995_13_gram333_checked : box21995_13_gram333.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram331_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram333_run box21995_13_gram333_left_eq box21995_13_gram333_right_eq box21995_13_gram334_checked box21995_13_gram453_checked

def box21995_13_gram331 : Tree 12 := .split 0 0x0 0 5 (165996850333630) box21995_13_gram332 box21995_13_gram333
private theorem box21995_13_gram331_checked : box21995_13_gram331.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram330_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram331_run box21995_13_gram331_left_eq box21995_13_gram331_right_eq box21995_13_gram332_checked box21995_13_gram333_checked

def box21995_13_gram330 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 1 11 (158974129434860) box21995_13_gram331 box21995_13_gram472
private theorem box21995_13_gram330_checked : box21995_13_gram330.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram330_run box21995_13_gram330_left_eq box21995_13_gram330_right_eq box21995_13_gram331_checked box21995_13_gram472_checked

def box21995_13_gram0 : Tree 12 := .split 6 0x805150212130321021852130 1 11 (115210183657349) box21995_13_gram1 box21995_13_gram330
private theorem box21995_13_gram0_checked : box21995_13_gram0.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_start = true :=
  Tree.checkToFrom_split_eq box21995_13_gram0_run box21995_13_gram0_left_eq box21995_13_gram0_right_eq box21995_13_gram1_checked box21995_13_gram330_checked

def box21995_13 : CoherenceTree 12 := .box box21995_13_gram0

theorem box21995_13_checked : box21995_13.withAngles row21995Pattern row21995Orientation.signs row21995Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21995Pattern) (s := row21995Orientation.signs) (cuts := row21995Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21995_13_gram0)
    box21995_13_start_eq box21995_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
