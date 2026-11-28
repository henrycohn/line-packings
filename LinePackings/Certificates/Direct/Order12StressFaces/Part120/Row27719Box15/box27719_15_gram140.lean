module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

/-! # Gram checks for row 27719 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram128_right.bind (run row27719Orientation.signs 4 0x3210a36521606310))).map Grid.toRows)
private def box27719_15_gram140_run0 : Option (Grid 12) := box27719_15_gram140_run0Rows.map Grid.ofRows
private theorem box27719_15_gram140_run0_eq : (box27719_15_gram128_right.bind (run row27719Orientation.signs 4 0x3210a36521606310)) = box27719_15_gram140_run0 := by decide +kernel

private theorem box27719_15_gram140_run : box27719_15_gram128_right.bind (run row27719Orientation.signs 4 0x3210a36521606310) = box27719_15_gram140_run0 :=
  box27719_15_gram140_run0_eq

private def box27719_15_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram140_run0 0 0 1 6 (187705735890370) false).map Grid.toRows)
private def box27719_15_gram140_left : Option (Grid 12) := box27719_15_gram140_leftRows.map Grid.ofRows
private theorem box27719_15_gram140_left_eq : splitChild? row27719Orientation.signs box27719_15_gram140_run0 0 0 1 6 (187705735890370) false = box27719_15_gram140_left := by decide +kernel

private def box27719_15_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram140_run0 0 0 1 6 (187705735890370) true).map Grid.toRows)
private def box27719_15_gram140_right : Option (Grid 12) := box27719_15_gram140_rightRows.map Grid.ofRows
private theorem box27719_15_gram140_right_eq : splitChild? row27719Orientation.signs box27719_15_gram140_run0 0 0 1 6 (187705735890370) true = box27719_15_gram140_right := by decide +kernel

private def box27719_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram140_left.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_15_gram141_run0 : Option (Grid 12) := box27719_15_gram141_run0Rows.map Grid.ofRows
private theorem box27719_15_gram141_run0_eq : (box27719_15_gram140_left.bind (run row27719Orientation.signs 1 0xb165)) = box27719_15_gram141_run0 := by decide +kernel

private theorem box27719_15_gram141_run : box27719_15_gram140_left.bind (run row27719Orientation.signs 1 0xb165) = box27719_15_gram141_run0 :=
  box27719_15_gram141_run0_eq

private def box27719_15_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram141_run0 0 0 0 6 (198459952293449) false).map Grid.toRows)
private def box27719_15_gram141_left : Option (Grid 12) := box27719_15_gram141_leftRows.map Grid.ofRows
private theorem box27719_15_gram141_left_eq : splitChild? row27719Orientation.signs box27719_15_gram141_run0 0 0 0 6 (198459952293449) false = box27719_15_gram141_left := by decide +kernel

private def box27719_15_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram141_run0 0 0 0 6 (198459952293449) true).map Grid.toRows)
private def box27719_15_gram141_right : Option (Grid 12) := box27719_15_gram141_rightRows.map Grid.ofRows
private theorem box27719_15_gram141_right_eq : splitChild? row27719Orientation.signs box27719_15_gram141_run0 0 0 0 6 (198459952293449) true = box27719_15_gram141_right := by decide +kernel

private def box27719_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram141_left.bind (run row27719Orientation.signs 24 0xba53403143b9b365532132505263506243b153213250b365b06552635062532132505263325052635061645121606310))).map Grid.toRows)
private def box27719_15_gram142_run0 : Option (Grid 12) := box27719_15_gram142_run0Rows.map Grid.ofRows
private theorem box27719_15_gram142_run0_eq : (box27719_15_gram141_left.bind (run row27719Orientation.signs 24 0xba53403143b9b365532132505263506243b153213250b365b06552635062532132505263325052635061645121606310)) = box27719_15_gram142_run0 := by decide +kernel

private theorem box27719_15_gram142_run : box27719_15_gram141_left.bind (run row27719Orientation.signs 24 0xba53403143b9b365532132505263506243b153213250b365b06552635062532132505263325052635061645121606310) = box27719_15_gram142_run0 :=
  box27719_15_gram142_run0_eq

private def box27719_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram142_run0 0 0 1 6 (176709175010836) false).map Grid.toRows)
private def box27719_15_gram142_left : Option (Grid 12) := box27719_15_gram142_leftRows.map Grid.ofRows
private theorem box27719_15_gram142_left_eq : splitChild? row27719Orientation.signs box27719_15_gram142_run0 0 0 1 6 (176709175010836) false = box27719_15_gram142_left := by decide +kernel

private def box27719_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram142_run0 0 0 1 6 (176709175010836) true).map Grid.toRows)
private def box27719_15_gram142_right : Option (Grid 12) := box27719_15_gram142_rightRows.map Grid.ofRows
private theorem box27719_15_gram142_right_eq : splitChild? row27719Orientation.signs box27719_15_gram142_run0 0 0 1 6 (176709175010836) true = box27719_15_gram142_right := by decide +kernel

private def box27719_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram142_left.bind (run row27719Orientation.signs 14 0x42a7a463a263a65364314231325043b9a3b8b3655061532121606310))).map Grid.toRows)
private def box27719_15_gram143_run0 : Option (Grid 12) := box27719_15_gram143_run0Rows.map Grid.ofRows
private theorem box27719_15_gram143_run0_eq : (box27719_15_gram142_left.bind (run row27719Orientation.signs 14 0x42a7a463a263a65364314231325043b9a3b8b3655061532121606310)) = box27719_15_gram143_run0 := by decide +kernel

private theorem box27719_15_gram143_run : box27719_15_gram142_left.bind (run row27719Orientation.signs 14 0x42a7a463a263a65364314231325043b9a3b8b3655061532121606310) = box27719_15_gram143_run0 :=
  box27719_15_gram143_run0_eq

def box27719_15_gram143 : Tree 12 := .close 14 0x42a7a463a263a65364314231325043b9a3b8b3655061532121606310
private theorem box27719_15_gram143_checked : box27719_15_gram143.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram142_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram143_run (by decide +kernel)

private def box27719_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram142_right.bind (run row27719Orientation.signs 31 0x654154216420542042a7a463a2635263a653506264b154b140b1b061643140315321b490325043b9a3b8b365b165216552639053b0615061532121606310))).map Grid.toRows)
private def box27719_15_gram144_run0 : Option (Grid 12) := box27719_15_gram144_run0Rows.map Grid.ofRows
private theorem box27719_15_gram144_run0_eq : (box27719_15_gram142_right.bind (run row27719Orientation.signs 31 0x654154216420542042a7a463a2635263a653506264b154b140b1b061643140315321b490325043b9a3b8b365b165216552639053b0615061532121606310)) = box27719_15_gram144_run0 := by decide +kernel

private theorem box27719_15_gram144_run : box27719_15_gram142_right.bind (run row27719Orientation.signs 31 0x654154216420542042a7a463a2635263a653506264b154b140b1b061643140315321b490325043b9a3b8b365b165216552639053b0615061532121606310) = box27719_15_gram144_run0 :=
  box27719_15_gram144_run0_eq

def box27719_15_gram144 : Tree 12 := .close 31 0x654154216420542042a7a463a2635263a653506264b154b140b1b061643140315321b490325043b9a3b8b365b165216552639053b0615061532121606310
private theorem box27719_15_gram144_checked : box27719_15_gram144.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram142_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram144_run (by decide +kernel)

def box27719_15_gram142 : Tree 12 := .split 24 0xba53403143b9b365532132505263506243b153213250b365b06552635062532132505263325052635061645121606310 1 6 (176709175010836) box27719_15_gram143 box27719_15_gram144
private theorem box27719_15_gram142_checked : box27719_15_gram142.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram141_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram142_run box27719_15_gram142_left_eq box27719_15_gram142_right_eq box27719_15_gram143_checked box27719_15_gram144_checked

private def box27719_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram141_right.bind (run row27719Orientation.signs 18 0x52635062532132502165b06598b352635062532152633250b36521655263506121606310))).map Grid.toRows)
private def box27719_15_gram145_run0 : Option (Grid 12) := box27719_15_gram145_run0Rows.map Grid.ofRows
private theorem box27719_15_gram145_run0_eq : (box27719_15_gram141_right.bind (run row27719Orientation.signs 18 0x52635062532132502165b06598b352635062532152633250b36521655263506121606310)) = box27719_15_gram145_run0 := by decide +kernel

private theorem box27719_15_gram145_run : box27719_15_gram141_right.bind (run row27719Orientation.signs 18 0x52635062532132502165b06598b352635062532152633250b36521655263506121606310) = box27719_15_gram145_run0 :=
  box27719_15_gram145_run0_eq

private def box27719_15_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram145_run0 0 0 1 6 (176709175010836) false).map Grid.toRows)
private def box27719_15_gram145_left : Option (Grid 12) := box27719_15_gram145_leftRows.map Grid.ofRows
private theorem box27719_15_gram145_left_eq : splitChild? row27719Orientation.signs box27719_15_gram145_run0 0 0 1 6 (176709175010836) false = box27719_15_gram145_left := by decide +kernel

private def box27719_15_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram145_run0 0 0 1 6 (176709175010836) true).map Grid.toRows)
private def box27719_15_gram145_right : Option (Grid 12) := box27719_15_gram145_rightRows.map Grid.ofRows
private theorem box27719_15_gram145_right_eq : splitChild? row27719Orientation.signs box27719_15_gram145_run0 0 0 1 6 (176709175010836) true = box27719_15_gram145_right := by decide +kernel

private def box27719_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram145_left.bind (run row27719Orientation.signs 32 0x542042a7a486a653a25384b164b14051403154215321b49043b942a7a486a386b365a2635263a653905386b184b164b154b143b1b0615321b4903250a386b365b165216584935263905343b1b0615061645153215490216032506310))).map Grid.toRows)
private def box27719_15_gram146_run0 : Option (Grid 12) := box27719_15_gram146_run0Rows.map Grid.ofRows
private theorem box27719_15_gram146_run0_eq : (box27719_15_gram145_left.bind (run row27719Orientation.signs 32 0x542042a7a486a653a25384b164b14051403154215321b49043b942a7a486a386b365a2635263a653905386b184b164b154b143b1b0615321b4903250a386b365b165216584935263905343b1b0615061645153215490216032506310)) = box27719_15_gram146_run0 := by decide +kernel

private def box27719_15_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram146_run0.bind (run row27719Orientation.signs 14 0x542042a7a486a653a25384b164b14051403154215321b49043b942a7))).map Grid.toRows)
private def box27719_15_gram146_run32 : Option (Grid 12) := box27719_15_gram146_run32Rows.map Grid.ofRows
private theorem box27719_15_gram146_run32_eq : (box27719_15_gram146_run0.bind (run row27719Orientation.signs 14 0x542042a7a486a653a25384b164b14051403154215321b49043b942a7)) = box27719_15_gram146_run32 := by decide +kernel

private theorem box27719_15_gram146_run : box27719_15_gram145_left.bind (run row27719Orientation.signs 46 0x542042a7a486a653a25384b164b14051403154215321b49043b942a7a486a386b365a2635263a653905386b184b164b154b143b1b0615321b4903250a386b365b165216584935263905343b1b0615061645153215490216032506310) = box27719_15_gram146_run32 :=
  run_from_eq row27719Orientation.signs 32 14 0x542042a7a486a653a25384b164b14051403154215321b49043b942a7a486a386b365a2635263a653905386b184b164b154b143b1b0615321b4903250a386b365b165216584935263905343b1b0615061645153215490216032506310 box27719_15_gram146_run0_eq (box27719_15_gram146_run32_eq)

def box27719_15_gram146 : Tree 12 := .close 46 0x542042a7a486a653a25384b164b14051403154215321b49043b942a7a486a386b365a2635263a653905386b184b164b154b143b1b0615321b4903250a386b365b165216584935263905343b1b0615061645153215490216032506310
private theorem box27719_15_gram146_checked : box27719_15_gram146.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram145_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram146_run (by decide +kernel)

private def box27719_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram145_right.bind (run row27719Orientation.signs 32 0x5421542042a7a486a653a253506284b164b1423140315321b49043b9a3b8b36521655263ba539053506254b143b1b0616451532154903250b365b16521658493526343b15061532121606310))).map Grid.toRows)
private def box27719_15_gram147_run0 : Option (Grid 12) := box27719_15_gram147_run0Rows.map Grid.ofRows
private theorem box27719_15_gram147_run0_eq : (box27719_15_gram145_right.bind (run row27719Orientation.signs 32 0x5421542042a7a486a653a253506284b164b1423140315321b49043b9a3b8b36521655263ba539053506254b143b1b0616451532154903250b365b16521658493526343b15061532121606310)) = box27719_15_gram147_run0 := by decide +kernel

private def box27719_15_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram147_run0.bind (run row27719Orientation.signs 6 0x5421542042a7a486a653a253))).map Grid.toRows)
private def box27719_15_gram147_run32 : Option (Grid 12) := box27719_15_gram147_run32Rows.map Grid.ofRows
private theorem box27719_15_gram147_run32_eq : (box27719_15_gram147_run0.bind (run row27719Orientation.signs 6 0x5421542042a7a486a653a253)) = box27719_15_gram147_run32 := by decide +kernel

private theorem box27719_15_gram147_run : box27719_15_gram145_right.bind (run row27719Orientation.signs 38 0x5421542042a7a486a653a253506284b164b1423140315321b49043b9a3b8b36521655263ba539053506254b143b1b0616451532154903250b365b16521658493526343b15061532121606310) = box27719_15_gram147_run32 :=
  run_from_eq row27719Orientation.signs 32 6 0x5421542042a7a486a653a253506284b164b1423140315321b49043b9a3b8b36521655263ba539053506254b143b1b0616451532154903250b365b16521658493526343b15061532121606310 box27719_15_gram147_run0_eq (box27719_15_gram147_run32_eq)

def box27719_15_gram147 : Tree 12 := .close 38 0x5421542042a7a486a653a253506284b164b1423140315321b49043b9a3b8b36521655263ba539053506254b143b1b0616451532154903250b365b16521658493526343b15061532121606310
private theorem box27719_15_gram147_checked : box27719_15_gram147.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram145_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram147_run (by decide +kernel)

def box27719_15_gram145 : Tree 12 := .split 18 0x52635062532132502165b06598b352635062532152633250b36521655263506121606310 1 6 (176709175010836) box27719_15_gram146 box27719_15_gram147
private theorem box27719_15_gram145_checked : box27719_15_gram145.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram141_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram145_run box27719_15_gram145_left_eq box27719_15_gram145_right_eq box27719_15_gram146_checked box27719_15_gram147_checked

def box27719_15_gram141 : Tree 12 := .split 1 0xb165 0 6 (198459952293449) box27719_15_gram142 box27719_15_gram145
private theorem box27719_15_gram141_checked : box27719_15_gram141.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram140_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram141_run box27719_15_gram141_left_eq box27719_15_gram141_right_eq box27719_15_gram142_checked box27719_15_gram145_checked

private def box27719_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram140_right.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_15_gram148_run0 : Option (Grid 12) := box27719_15_gram148_run0Rows.map Grid.ofRows
private theorem box27719_15_gram148_run0_eq : (box27719_15_gram140_right.bind (run row27719Orientation.signs 1 0xb165)) = box27719_15_gram148_run0 := by decide +kernel

private theorem box27719_15_gram148_run : box27719_15_gram140_right.bind (run row27719Orientation.signs 1 0xb165) = box27719_15_gram148_run0 :=
  box27719_15_gram148_run0_eq

private def box27719_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram148_run0 0 0 0 6 (198459952293449) false).map Grid.toRows)
private def box27719_15_gram148_left : Option (Grid 12) := box27719_15_gram148_leftRows.map Grid.ofRows
private theorem box27719_15_gram148_left_eq : splitChild? row27719Orientation.signs box27719_15_gram148_run0 0 0 0 6 (198459952293449) false = box27719_15_gram148_left := by decide +kernel

private def box27719_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram148_run0 0 0 0 6 (198459952293449) true).map Grid.toRows)
private def box27719_15_gram148_right : Option (Grid 12) := box27719_15_gram148_rightRows.map Grid.ofRows
private theorem box27719_15_gram148_right_eq : splitChild? row27719Orientation.signs box27719_15_gram148_run0 0 0 0 6 (198459952293449) true = box27719_15_gram148_right := by decide +kernel

private def box27719_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram148_left.bind (run row27719Orientation.signs 8 0x50625321321021655263321021606310))).map Grid.toRows)
private def box27719_15_gram149_run0 : Option (Grid 12) := box27719_15_gram149_run0Rows.map Grid.ofRows
private theorem box27719_15_gram149_run0_eq : (box27719_15_gram148_left.bind (run row27719Orientation.signs 8 0x50625321321021655263321021606310)) = box27719_15_gram149_run0 := by decide +kernel

private theorem box27719_15_gram149_run : box27719_15_gram148_left.bind (run row27719Orientation.signs 8 0x50625321321021655263321021606310) = box27719_15_gram149_run0 :=
  box27719_15_gram149_run0_eq

private def box27719_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram149_run0 0 0 1 6 (198702296769904) false).map Grid.toRows)
private def box27719_15_gram149_left : Option (Grid 12) := box27719_15_gram149_leftRows.map Grid.ofRows
private theorem box27719_15_gram149_left_eq : splitChild? row27719Orientation.signs box27719_15_gram149_run0 0 0 1 6 (198702296769904) false = box27719_15_gram149_left := by decide +kernel

private def box27719_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram149_run0 0 0 1 6 (198702296769904) true).map Grid.toRows)
private def box27719_15_gram149_right : Option (Grid 12) := box27719_15_gram149_rightRows.map Grid.ofRows
private theorem box27719_15_gram149_right_eq : splitChild? row27719Orientation.signs box27719_15_gram149_run0 0 0 1 6 (198702296769904) true = box27719_15_gram149_right := by decide +kernel

private def box27719_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram149_left.bind (run row27719Orientation.signs 29 0x84a643b9a3b821655263ba53645143503250b365a463506254b164515321b49040b1b0615410a386b1652165b065526390535061532121606310))).map Grid.toRows)
private def box27719_15_gram150_run0 : Option (Grid 12) := box27719_15_gram150_run0Rows.map Grid.ofRows
private theorem box27719_15_gram150_run0_eq : (box27719_15_gram149_left.bind (run row27719Orientation.signs 29 0x84a643b9a3b821655263ba53645143503250b365a463506254b164515321b49040b1b0615410a386b1652165b065526390535061532121606310)) = box27719_15_gram150_run0 := by decide +kernel

private theorem box27719_15_gram150_run : box27719_15_gram149_left.bind (run row27719Orientation.signs 29 0x84a643b9a3b821655263ba53645143503250b365a463506254b164515321b49040b1b0615410a386b1652165b065526390535061532121606310) = box27719_15_gram150_run0 :=
  box27719_15_gram150_run0_eq

private def box27719_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram150_run0 0 0 0 6 (192840499615454) false).map Grid.toRows)
private def box27719_15_gram150_left : Option (Grid 12) := box27719_15_gram150_leftRows.map Grid.ofRows
private theorem box27719_15_gram150_left_eq : splitChild? row27719Orientation.signs box27719_15_gram150_run0 0 0 0 6 (192840499615454) false = box27719_15_gram150_left := by decide +kernel

private def box27719_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram150_run0 0 0 0 6 (192840499615454) true).map Grid.toRows)
private def box27719_15_gram150_right : Option (Grid 12) := box27719_15_gram150_rightRows.map Grid.ofRows
private theorem box27719_15_gram150_right_eq : splitChild? row27719Orientation.signs box27719_15_gram150_run0 0 0 0 6 (192840499615454) true = box27719_15_gram150_right := by decide +kernel

private def box27719_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram150_left.bind (run row27719Orientation.signs 14 0x604264514031542143b942a7a486b3658463a653a253532121606310))).map Grid.toRows)
private def box27719_15_gram151_run0 : Option (Grid 12) := box27719_15_gram151_run0Rows.map Grid.ofRows
private theorem box27719_15_gram151_run0_eq : (box27719_15_gram150_left.bind (run row27719Orientation.signs 14 0x604264514031542143b942a7a486b3658463a653a253532121606310)) = box27719_15_gram151_run0 := by decide +kernel

private theorem box27719_15_gram151_run : box27719_15_gram150_left.bind (run row27719Orientation.signs 14 0x604264514031542143b942a7a486b3658463a653a253532121606310) = box27719_15_gram151_run0 :=
  box27719_15_gram151_run0_eq

def box27719_15_gram151 : Tree 12 := .close 14 0x604264514031542143b942a7a486b3658463a653a253532121606310
private theorem box27719_15_gram151_checked : box27719_15_gram151.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram150_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram151_run (by decide +kernel)

private def box27719_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram150_right.bind (run row27719Orientation.signs 15 0x50424031542143b942a7a486b36584635263a653a2535062532121606310))).map Grid.toRows)
private def box27719_15_gram152_run0 : Option (Grid 12) := box27719_15_gram152_run0Rows.map Grid.ofRows
private theorem box27719_15_gram152_run0_eq : (box27719_15_gram150_right.bind (run row27719Orientation.signs 15 0x50424031542143b942a7a486b36584635263a653a2535062532121606310)) = box27719_15_gram152_run0 := by decide +kernel

private theorem box27719_15_gram152_run : box27719_15_gram150_right.bind (run row27719Orientation.signs 15 0x50424031542143b942a7a486b36584635263a653a2535062532121606310) = box27719_15_gram152_run0 :=
  box27719_15_gram152_run0_eq

def box27719_15_gram152 : Tree 12 := .close 15 0x50424031542143b942a7a486b36584635263a653a2535062532121606310
private theorem box27719_15_gram152_checked : box27719_15_gram152.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram150_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram152_run (by decide +kernel)

def box27719_15_gram150 : Tree 12 := .split 29 0x84a643b9a3b821655263ba53645143503250b365a463506254b164515321b49040b1b0615410a386b1652165b065526390535061532121606310 0 6 (192840499615454) box27719_15_gram151 box27719_15_gram152
private theorem box27719_15_gram150_checked : box27719_15_gram150.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram149_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram150_run box27719_15_gram150_left_eq box27719_15_gram150_right_eq box27719_15_gram151_checked box27719_15_gram152_checked

private def box27719_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram149_right.bind (run row27719Orientation.signs 32 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b051534195b0b490321073a6736490535062764254b140b1645142515341b02195b042b0b490b210b365b265216573949764849352639653905354b16451b051534195b0b49043109053506254b140b1b0515321b02195b0b4903210b265216552639053506240b1b0515321b021435054103210a386b265b1652165b065526350616310))).map Grid.toRows)
private def box27719_15_gram153_run0 : Option (Grid 12) := box27719_15_gram153_run0Rows.map Grid.ofRows
private theorem box27719_15_gram153_run0_eq : (box27719_15_gram149_right.bind (run row27719Orientation.signs 32 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b051534195b0b490321073a6736490535062764254b140b1645142515341b02195b042b0b490b210b365b265216573949764849352639653905354b16451b051534195b0b49043109053506254b140b1b0515321b02195b0b4903210b265216552639053506240b1b0515321b021435054103210a386b265b1652165b065526350616310)) = box27719_15_gram153_run0 := by decide +kernel

private def box27719_15_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram153_run0.bind (run row27719Orientation.signs 32 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b051534195b0b490321073a6736490535062764254b140b1645142515341b02195b042b0b490b210b365b265216573949764849352639653905354b16451b051534195b0))).map Grid.toRows)
private def box27719_15_gram153_run32 : Option (Grid 12) := box27719_15_gram153_run32Rows.map Grid.ofRows
private theorem box27719_15_gram153_run32_eq : (box27719_15_gram153_run0.bind (run row27719Orientation.signs 32 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b051534195b0b490321073a6736490535062764254b140b1645142515341b02195b042b0b490b210b365b265216573949764849352639653905354b16451b051534195b0)) = box27719_15_gram153_run32 := by decide +kernel

private def box27719_15_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram153_run32.bind (run row27719Orientation.signs 32 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b0515341))).map Grid.toRows)
private def box27719_15_gram153_run64 : Option (Grid 12) := box27719_15_gram153_run64Rows.map Grid.ofRows
private theorem box27719_15_gram153_run64_eq : (box27719_15_gram153_run32.bind (run row27719Orientation.signs 32 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b0515341)) = box27719_15_gram153_run64 := by decide +kernel

private def box27719_15_gram153_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram153_run64.bind (run row27719Orientation.signs 15 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a6))).map Grid.toRows)
private def box27719_15_gram153_run96 : Option (Grid 12) := box27719_15_gram153_run96Rows.map Grid.ofRows
private theorem box27719_15_gram153_run96_eq : (box27719_15_gram153_run64.bind (run row27719Orientation.signs 15 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a6)) = box27719_15_gram153_run96 := by decide +kernel

private theorem box27719_15_gram153_run : box27719_15_gram149_right.bind (run row27719Orientation.signs 111 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b051534195b0b490321073a6736490535062764254b140b1645142515341b02195b042b0b490b210b365b265216573949764849352639653905354b16451b051534195b0b49043109053506254b140b1b0515321b02195b0b4903210b265216552639053506240b1b0515321b021435054103210a386b265b1652165b065526350616310) = box27719_15_gram153_run96 :=
  run_from_eq row27719Orientation.signs 32 79 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b051534195b0b490321073a6736490535062764254b140b1645142515341b02195b042b0b490b210b365b265216573949764849352639653905354b16451b051534195b0b49043109053506254b140b1b0515321b02195b0b4903210b265216552639053506240b1b0515321b021435054103210a386b265b1652165b065526350616310 box27719_15_gram153_run0_eq (run_from_eq row27719Orientation.signs 32 47 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b051534195b0b490321073a6736490535062764254b140b1645142515341b02195b042b0b490b210b365b265216573949764849352639653905354b16451b051534195b0 box27719_15_gram153_run32_eq (run_from_eq row27719Orientation.signs 32 15 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b0515341 box27719_15_gram153_run64_eq (box27719_15_gram153_run96_eq)))

def box27719_15_gram153 : Tree 12 := .close 111 0xb38787a6a6b586b4ba6473648493ba83b352b732763273b843b8b38787a684a6a386a476a376b365b26586b4b7647364763284b164515341b4904310b210321084a673a6a486a4762165736498b352639053763284b154b16451b051534195b0b490321073a6736490535062764254b140b1645142515341b02195b042b0b490b210b365b265216573949764849352639653905354b16451b051534195b0b49043109053506254b140b1b0515321b02195b0b4903210b265216552639053506240b1b0515321b021435054103210a386b265b1652165b065526350616310
private theorem box27719_15_gram153_checked : box27719_15_gram153.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram153_run (by decide +kernel)

def box27719_15_gram149 : Tree 12 := .split 8 0x50625321321021655263321021606310 1 6 (198702296769904) box27719_15_gram150 box27719_15_gram153
private theorem box27719_15_gram149_checked : box27719_15_gram149.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram149_run box27719_15_gram149_left_eq box27719_15_gram149_right_eq box27719_15_gram150_checked box27719_15_gram153_checked

private def box27719_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram148_right.bind (run row27719Orientation.signs 14 0xb051b06598b350625263532150213210b36521655263321021606310))).map Grid.toRows)
private def box27719_15_gram154_run0 : Option (Grid 12) := box27719_15_gram154_run0Rows.map Grid.ofRows
private theorem box27719_15_gram154_run0_eq : (box27719_15_gram148_right.bind (run row27719Orientation.signs 14 0xb051b06598b350625263532150213210b36521655263321021606310)) = box27719_15_gram154_run0 := by decide +kernel

private theorem box27719_15_gram154_run : box27719_15_gram148_right.bind (run row27719Orientation.signs 14 0xb051b06598b350625263532150213210b36521655263321021606310) = box27719_15_gram154_run0 :=
  box27719_15_gram154_run0_eq

private def box27719_15_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram154_run0 0 0 1 6 (198702296769904) false).map Grid.toRows)
private def box27719_15_gram154_left : Option (Grid 12) := box27719_15_gram154_leftRows.map Grid.ofRows
private theorem box27719_15_gram154_left_eq : splitChild? row27719Orientation.signs box27719_15_gram154_run0 0 0 1 6 (198702296769904) false = box27719_15_gram154_left := by decide +kernel

private def box27719_15_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram154_run0 0 0 1 6 (198702296769904) true).map Grid.toRows)
private def box27719_15_gram154_right : Option (Grid 12) := box27719_15_gram154_rightRows.map Grid.ofRows
private theorem box27719_15_gram154_right_eq : splitChild? row27719Orientation.signs box27719_15_gram154_run0 0 0 1 6 (198702296769904) true = box27719_15_gram154_right := by decide +kernel

private def box27719_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram154_left.bind (run row27719Orientation.signs 32 0x54212160542042a7a48686b4a25350624062604284b164514251b4906420a3b842a784a6a486ba53a2539053a47284b154b140b164514251b051b3215321b02195b0b4903210a3b8b365b26521655263ba53a2539053506254b140b1b3215321b021b49054903210a386b265b1652165b06584935263905343b15061532121606310))).map Grid.toRows)
private def box27719_15_gram155_run0 : Option (Grid 12) := box27719_15_gram155_run0Rows.map Grid.ofRows
private theorem box27719_15_gram155_run0_eq : (box27719_15_gram154_left.bind (run row27719Orientation.signs 32 0x54212160542042a7a48686b4a25350624062604284b164514251b4906420a3b842a784a6a486ba53a2539053a47284b154b140b164514251b051b3215321b02195b0b4903210a3b8b365b26521655263ba53a2539053506254b140b1b3215321b021b49054903210a386b265b1652165b06584935263905343b15061532121606310)) = box27719_15_gram155_run0 := by decide +kernel

private def box27719_15_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram155_run0.bind (run row27719Orientation.signs 32 0x54212160542042a7a48686b4a25350624062604284b164514251b4906420a3b842a784a6a486ba53a2539053a47284b154b140b164514251b051b3215321b02195b0))).map Grid.toRows)
private def box27719_15_gram155_run32 : Option (Grid 12) := box27719_15_gram155_run32Rows.map Grid.ofRows
private theorem box27719_15_gram155_run32_eq : (box27719_15_gram155_run0.bind (run row27719Orientation.signs 32 0x54212160542042a7a48686b4a25350624062604284b164514251b4906420a3b842a784a6a486ba53a2539053a47284b154b140b164514251b051b3215321b02195b0)) = box27719_15_gram155_run32 := by decide +kernel

private def box27719_15_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram155_run32.bind (run row27719Orientation.signs 1 0x5421))).map Grid.toRows)
private def box27719_15_gram155_run64 : Option (Grid 12) := box27719_15_gram155_run64Rows.map Grid.ofRows
private theorem box27719_15_gram155_run64_eq : (box27719_15_gram155_run32.bind (run row27719Orientation.signs 1 0x5421)) = box27719_15_gram155_run64 := by decide +kernel

private theorem box27719_15_gram155_run : box27719_15_gram154_left.bind (run row27719Orientation.signs 65 0x54212160542042a7a48686b4a25350624062604284b164514251b4906420a3b842a784a6a486ba53a2539053a47284b154b140b164514251b051b3215321b02195b0b4903210a3b8b365b26521655263ba53a2539053506254b140b1b3215321b021b49054903210a386b265b1652165b06584935263905343b15061532121606310) = box27719_15_gram155_run64 :=
  run_from_eq row27719Orientation.signs 32 33 0x54212160542042a7a48686b4a25350624062604284b164514251b4906420a3b842a784a6a486ba53a2539053a47284b154b140b164514251b051b3215321b02195b0b4903210a3b8b365b26521655263ba53a2539053506254b140b1b3215321b021b49054903210a386b265b1652165b06584935263905343b15061532121606310 box27719_15_gram155_run0_eq (run_from_eq row27719Orientation.signs 32 1 0x54212160542042a7a48686b4a25350624062604284b164514251b4906420a3b842a784a6a486ba53a2539053a47284b154b140b164514251b051b3215321b02195b0 box27719_15_gram155_run32_eq (box27719_15_gram155_run64_eq))

def box27719_15_gram155 : Tree 12 := .close 65 0x54212160542042a7a48686b4a25350624062604284b164514251b4906420a3b842a784a6a486ba53a2539053a47284b154b140b164514251b051b3215321b02195b0b4903210a3b8b365b26521655263ba53a2539053506254b140b1b3215321b021b49054903210a386b265b1652165b06584935263905343b15061532121606310
private theorem box27719_15_gram155_checked : box27719_15_gram155.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram154_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram155_run (by decide +kernel)

private def box27719_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram154_right.bind (run row27719Orientation.signs 3 0x605252102165))).map Grid.toRows)
private def box27719_15_gram156_run0 : Option (Grid 12) := box27719_15_gram156_run0Rows.map Grid.ofRows
private theorem box27719_15_gram156_run0_eq : (box27719_15_gram154_right.bind (run row27719Orientation.signs 3 0x605252102165)) = box27719_15_gram156_run0 := by decide +kernel

private theorem box27719_15_gram156_run : box27719_15_gram154_right.bind (run row27719Orientation.signs 3 0x605252102165) = box27719_15_gram156_run0 :=
  box27719_15_gram156_run0_eq

def box27719_15_gram156 : Tree 12 := .close 3 0x605252102165
private theorem box27719_15_gram156_checked : box27719_15_gram156.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram154_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram156_run (by decide +kernel)

def box27719_15_gram154 : Tree 12 := .split 14 0xb051b06598b350625263532150213210b36521655263321021606310 1 6 (198702296769904) box27719_15_gram155 box27719_15_gram156
private theorem box27719_15_gram154_checked : box27719_15_gram154.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram148_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram154_run box27719_15_gram154_left_eq box27719_15_gram154_right_eq box27719_15_gram155_checked box27719_15_gram156_checked

def box27719_15_gram148 : Tree 12 := .split 1 0xb165 0 6 (198459952293449) box27719_15_gram149 box27719_15_gram154
private theorem box27719_15_gram148_checked : box27719_15_gram148.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram140_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram148_run box27719_15_gram148_left_eq box27719_15_gram148_right_eq box27719_15_gram149_checked box27719_15_gram154_checked

def box27719_15_gram140 : Tree 12 := .split 4 0x3210a36521606310 1 6 (187705735890370) box27719_15_gram141 box27719_15_gram148
theorem box27719_15_gram140_checked : box27719_15_gram140.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram128_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram140_run box27719_15_gram140_left_eq box27719_15_gram140_right_eq box27719_15_gram141_checked box27719_15_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
