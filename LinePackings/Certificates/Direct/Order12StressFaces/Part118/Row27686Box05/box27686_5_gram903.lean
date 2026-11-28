module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram902_left.bind (run row27686Orientation.signs 9 0x807387a17183817387a184717183708387a1))).map Grid.toRows)
private def box27686_5_gram903_run0 : Option (Grid 12) := box27686_5_gram903_run0Rows.map Grid.ofRows
private theorem box27686_5_gram903_run0_eq : (box27686_5_gram902_left.bind (run row27686Orientation.signs 9 0x807387a17183817387a184717183708387a1)) = box27686_5_gram903_run0 := by decide +kernel

private theorem box27686_5_gram903_run : box27686_5_gram902_left.bind (run row27686Orientation.signs 9 0x807387a17183817387a184717183708387a1) = box27686_5_gram903_run0 :=
  box27686_5_gram903_run0_eq

private def box27686_5_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram903_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram903_left : Option (Grid 12) := box27686_5_gram903_leftRows.map Grid.ofRows
private theorem box27686_5_gram903_left_eq : splitChild? row27686Orientation.signs box27686_5_gram903_run0 0 0 1 10 (39866347068118) false = box27686_5_gram903_left := by decide +kernel

private def box27686_5_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram903_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram903_right : Option (Grid 12) := box27686_5_gram903_rightRows.map Grid.ofRows
private theorem box27686_5_gram903_right_eq : splitChild? row27686Orientation.signs box27686_5_gram903_run0 0 0 1 10 (39866347068118) true = box27686_5_gram903_right := by decide +kernel

private def box27686_5_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram903_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183b083817321736072b06287a154a1b781a4817381708140817651983197318731903180318490978032709840b193b783b183918371838473817380739143607287a175a173817081408143717651873180318490b3a8a38771838473817387a175a17381987197318731))).map Grid.toRows)
private def box27686_5_gram904_run0 : Option (Grid 12) := box27686_5_gram904_run0Rows.map Grid.ofRows
private theorem box27686_5_gram904_run0_eq : (box27686_5_gram903_left.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183b083817321736072b06287a154a1b781a4817381708140817651983197318731903180318490978032709840b193b783b183918371838473817380739143607287a175a173817081408143717651873180318490b3a8a38771838473817387a175a17381987197318731)) = box27686_5_gram904_run0 := by decide +kernel

private def box27686_5_gram904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram904_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183b083817321736072b06287a154a1b781a481738170814081765198319731873190318031849097803270))).map Grid.toRows)
private def box27686_5_gram904_run32 : Option (Grid 12) := box27686_5_gram904_run32Rows.map Grid.ofRows
private theorem box27686_5_gram904_run32_eq : (box27686_5_gram904_run0.bind (run row27686Orientation.signs 32 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183b083817321736072b06287a154a1b781a481738170814081765198319731873190318031849097803270)) = box27686_5_gram904_run32 := by decide +kernel

private def box27686_5_gram904_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram904_run32.bind (run row27686Orientation.signs 10 0x32103287218782b67183217387a1b2a1ba817381))).map Grid.toRows)
private def box27686_5_gram904_run64 : Option (Grid 12) := box27686_5_gram904_run64Rows.map Grid.ofRows
private theorem box27686_5_gram904_run64_eq : (box27686_5_gram904_run32.bind (run row27686Orientation.signs 10 0x32103287218782b67183217387a1b2a1ba817381)) = box27686_5_gram904_run64 := by decide +kernel

private theorem box27686_5_gram904_run : box27686_5_gram903_left.bind (run row27686Orientation.signs 74 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183b083817321736072b06287a154a1b781a4817381708140817651983197318731903180318490978032709840b193b783b183918371838473817380739143607287a175a173817081408143717651873180318490b3a8a38771838473817387a175a17381987197318731) = box27686_5_gram904_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183b083817321736072b06287a154a1b781a4817381708140817651983197318731903180318490978032709840b193b783b183918371838473817380739143607287a175a173817081408143717651873180318490b3a8a38771838473817387a175a17381987197318731 box27686_5_gram904_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183b083817321736072b06287a154a1b781a481738170814081765198319731873190318031849097803270 box27686_5_gram904_run32_eq (box27686_5_gram904_run64_eq))

def box27686_5_gram904 : Tree 12 := .close 74 0x32103287218782b67183217387a1b2a1ba817381a2718731b18032708640b098b197ba8764a591837183b083817321736072b06287a154a1b781a4817381708140817651983197318731903180318490978032709840b193b783b183918371838473817380739143607287a175a173817081408143717651873180318490b3a8a38771838473817387a175a17381987197318731
private theorem box27686_5_gram904_checked : box27686_5_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram903_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram904_run (by decide +kernel)

private def box27686_5_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram903_right.bind (run row27686Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27686_5_gram905_run0 : Option (Grid 12) := box27686_5_gram905_run0Rows.map Grid.ofRows
private theorem box27686_5_gram905_run0_eq : (box27686_5_gram903_right.bind (run row27686Orientation.signs 1 0xa387)) = box27686_5_gram905_run0 := by decide +kernel

private theorem box27686_5_gram905_run : box27686_5_gram903_right.bind (run row27686Orientation.signs 1 0xa387) = box27686_5_gram905_run0 :=
  box27686_5_gram905_run0_eq

private def box27686_5_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram905_run0 0 0 3 7 (129554246429301) false).map Grid.toRows)
private def box27686_5_gram905_left : Option (Grid 12) := box27686_5_gram905_leftRows.map Grid.ofRows
private theorem box27686_5_gram905_left_eq : splitChild? row27686Orientation.signs box27686_5_gram905_run0 0 0 3 7 (129554246429301) false = box27686_5_gram905_left := by decide +kernel

private def box27686_5_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram905_run0 0 0 3 7 (129554246429301) true).map Grid.toRows)
private def box27686_5_gram905_right : Option (Grid 12) := box27686_5_gram905_rightRows.map Grid.ofRows
private theorem box27686_5_gram905_right_eq : splitChild? row27686Orientation.signs box27686_5_gram905_run0 0 0 3 7 (129554246429301) true = box27686_5_gram905_right := by decide +kernel

private def box27686_5_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram905_left.bind (run row27686Orientation.signs 25 0xb1838490b398983191838031817387a198409230817387a180318490918032709840b783b083708384738173a07380737081))).map Grid.toRows)
private def box27686_5_gram906_run0 : Option (Grid 12) := box27686_5_gram906_run0Rows.map Grid.ofRows
private theorem box27686_5_gram906_run0_eq : (box27686_5_gram905_left.bind (run row27686Orientation.signs 25 0xb1838490b398983191838031817387a198409230817387a180318490918032709840b783b083708384738173a07380737081)) = box27686_5_gram906_run0 := by decide +kernel

private theorem box27686_5_gram906_run : box27686_5_gram905_left.bind (run row27686Orientation.signs 25 0xb1838490b398983191838031817387a198409230817387a180318490918032709840b783b083708384738173a07380737081) = box27686_5_gram906_run0 :=
  box27686_5_gram906_run0_eq

private def box27686_5_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram906_run0 0 0 1 7 (-30288054892223) false).map Grid.toRows)
private def box27686_5_gram906_left : Option (Grid 12) := box27686_5_gram906_leftRows.map Grid.ofRows
private theorem box27686_5_gram906_left_eq : splitChild? row27686Orientation.signs box27686_5_gram906_run0 0 0 1 7 (-30288054892223) false = box27686_5_gram906_left := by decide +kernel

private def box27686_5_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram906_run0 0 0 1 7 (-30288054892223) true).map Grid.toRows)
private def box27686_5_gram906_right : Option (Grid 12) := box27686_5_gram906_rightRows.map Grid.ofRows
private theorem box27686_5_gram906_right_eq : splitChild? row27686Orientation.signs box27686_5_gram906_run0 0 0 1 7 (-30288054892223) true = box27686_5_gram906_right := by decide +kernel

private def box27686_5_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram906_left.bind (run row27686Orientation.signs 4 0x8174817384a1a471))).map Grid.toRows)
private def box27686_5_gram907_run0 : Option (Grid 12) := box27686_5_gram907_run0Rows.map Grid.ofRows
private theorem box27686_5_gram907_run0_eq : (box27686_5_gram906_left.bind (run row27686Orientation.signs 4 0x8174817384a1a471)) = box27686_5_gram907_run0 := by decide +kernel

private theorem box27686_5_gram907_run : box27686_5_gram906_left.bind (run row27686Orientation.signs 4 0x8174817384a1a471) = box27686_5_gram907_run0 :=
  box27686_5_gram907_run0_eq

def box27686_5_gram907 : Tree 12 := .close 4 0x8174817384a1a471
private theorem box27686_5_gram907_checked : box27686_5_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram906_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram907_run (by decide +kernel)

private def box27686_5_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram906_right.bind (run row27686Orientation.signs 30 0x607263b996b8765386406320607276536472645184906320427321736072408185715471765197803270a983827375a184a17081a471437197317031))).map Grid.toRows)
private def box27686_5_gram908_run0 : Option (Grid 12) := box27686_5_gram908_run0Rows.map Grid.ofRows
private theorem box27686_5_gram908_run0_eq : (box27686_5_gram906_right.bind (run row27686Orientation.signs 30 0x607263b996b8765386406320607276536472645184906320427321736072408185715471765197803270a983827375a184a17081a471437197317031)) = box27686_5_gram908_run0 := by decide +kernel

private theorem box27686_5_gram908_run : box27686_5_gram906_right.bind (run row27686Orientation.signs 30 0x607263b996b8765386406320607276536472645184906320427321736072408185715471765197803270a983827375a184a17081a471437197317031) = box27686_5_gram908_run0 :=
  box27686_5_gram908_run0_eq

private def box27686_5_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram908_run0 0 0 1 10 (51654193053203) false).map Grid.toRows)
private def box27686_5_gram908_left : Option (Grid 12) := box27686_5_gram908_leftRows.map Grid.ofRows
private theorem box27686_5_gram908_left_eq : splitChild? row27686Orientation.signs box27686_5_gram908_run0 0 0 1 10 (51654193053203) false = box27686_5_gram908_left := by decide +kernel

private def box27686_5_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram908_run0 0 0 1 10 (51654193053203) true).map Grid.toRows)
private def box27686_5_gram908_right : Option (Grid 12) := box27686_5_gram908_rightRows.map Grid.ofRows
private theorem box27686_5_gram908_right_eq : splitChild? row27686Orientation.signs box27686_5_gram908_run0 0 0 1 10 (51654193053203) true = box27686_5_gram908_right := by decide +kernel

private def box27686_5_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram908_left.bind (run row27686Orientation.signs 32 0x80b990b8b06260a996b8b297a685a983607285a1b781a381a081a97198319731803192a097808640b193a983918381737653645387a175a184a154a1a081a971a471a371a271))).map Grid.toRows)
private def box27686_5_gram909_run0 : Option (Grid 12) := box27686_5_gram909_run0Rows.map Grid.ofRows
private theorem box27686_5_gram909_run0_eq : (box27686_5_gram908_left.bind (run row27686Orientation.signs 32 0x80b990b8b06260a996b8b297a685a983607285a1b781a381a081a97198319731803192a097808640b193a983918381737653645387a175a184a154a1a081a971a471a371a271)) = box27686_5_gram909_run0 := by decide +kernel

private def box27686_5_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram909_run0.bind (run row27686Orientation.signs 3 0x80b990b8b062))).map Grid.toRows)
private def box27686_5_gram909_run32 : Option (Grid 12) := box27686_5_gram909_run32Rows.map Grid.ofRows
private theorem box27686_5_gram909_run32_eq : (box27686_5_gram909_run0.bind (run row27686Orientation.signs 3 0x80b990b8b062)) = box27686_5_gram909_run32 := by decide +kernel

private theorem box27686_5_gram909_run : box27686_5_gram908_left.bind (run row27686Orientation.signs 35 0x80b990b8b06260a996b8b297a685a983607285a1b781a381a081a97198319731803192a097808640b193a983918381737653645387a175a184a154a1a081a971a471a371a271) = box27686_5_gram909_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x80b990b8b06260a996b8b297a685a983607285a1b781a381a081a97198319731803192a097808640b193a983918381737653645387a175a184a154a1a081a971a471a371a271 box27686_5_gram909_run0_eq (box27686_5_gram909_run32_eq)

def box27686_5_gram909 : Tree 12 := .close 35 0x80b990b8b06260a996b8b297a685a983607285a1b781a381a081a97198319731803192a097808640b193a983918381737653645387a175a184a154a1a081a971a471a371a271
private theorem box27686_5_gram909_checked : box27686_5_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram908_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram909_run (by decide +kernel)

private def box27686_5_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram908_right.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b183918381737653607287a184a1b781a481a0817081408164519831803192a0a6908490978032708640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685918381737653645387a185a175a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_5_gram910_run0 : Option (Grid 12) := box27686_5_gram910_run0Rows.map Grid.ofRows
private theorem box27686_5_gram910_run0_eq : (box27686_5_gram908_right.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b183918381737653607287a184a1b781a481a0817081408164519831803192a0a6908490978032708640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685918381737653645387a185a175a184a154a1a471a371a271)) = box27686_5_gram910_run0 := by decide +kernel

private def box27686_5_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram910_run0.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b183918381737653607287a184a1b781a481a0817081408164519831803192a0a6908490978032708640632096b8b398b197a38761a5a685a983918381737653607287a1))).map Grid.toRows)
private def box27686_5_gram910_run32 : Option (Grid 12) := box27686_5_gram910_run32Rows.map Grid.ofRows
private theorem box27686_5_gram910_run32_eq : (box27686_5_gram910_run0.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b183918381737653607287a184a1b781a481a0817081408164519831803192a0a6908490978032708640632096b8b398b197a38761a5a685a983918381737653607287a1)) = box27686_5_gram910_run32 := by decide +kernel

private def box27686_5_gram910_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram910_run32.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b1839183))).map Grid.toRows)
private def box27686_5_gram910_run64 : Option (Grid 12) := box27686_5_gram910_run64Rows.map Grid.ofRows
private theorem box27686_5_gram910_run64_eq : (box27686_5_gram910_run32.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b1839183)) = box27686_5_gram910_run64 := by decide +kernel

private def box27686_5_gram910_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram910_run64.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490))).map Grid.toRows)
private def box27686_5_gram910_run96 : Option (Grid 12) := box27686_5_gram910_run96Rows.map Grid.ofRows
private theorem box27686_5_gram910_run96_eq : (box27686_5_gram910_run64.bind (run row27686Orientation.signs 32 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490)) = box27686_5_gram910_run96 := by decide +kernel

private def box27686_5_gram910_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram910_run96.bind (run row27686Orientation.signs 10 0x42b992b8428782b6b2818271b4802180b2972187))).map Grid.toRows)
private def box27686_5_gram910_run128 : Option (Grid 12) := box27686_5_gram910_run128Rows.map Grid.ofRows
private theorem box27686_5_gram910_run128_eq : (box27686_5_gram910_run96.bind (run row27686Orientation.signs 10 0x42b992b8428782b6b2818271b4802180b2972187)) = box27686_5_gram910_run128 := by decide +kernel

private theorem box27686_5_gram910_run : box27686_5_gram908_right.bind (run row27686Orientation.signs 138 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b183918381737653607287a184a1b781a481a0817081408164519831803192a0a6908490978032708640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685918381737653645387a185a175a184a154a1a471a371a271) = box27686_5_gram910_run128 :=
  run_from_eq row27686Orientation.signs 32 106 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b183918381737653607287a184a1b781a481a0817081408164519831803192a0a6908490978032708640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685918381737653645387a185a175a184a154a1a471a371a271 box27686_5_gram910_run0_eq (run_from_eq row27686Orientation.signs 32 74 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b183918381737653607287a184a1b781a481a0817081408164519831803192a0a6908490978032708640632096b8b398b197a38761a5a685a983918381737653607287a1 box27686_5_gram910_run32_eq (run_from_eq row27686Orientation.signs 32 42 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b1839183 box27686_5_gram910_run64_eq (run_from_eq row27686Orientation.signs 32 10 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490 box27686_5_gram910_run96_eq (box27686_5_gram910_run128_eq))))

def box27686_5_gram910 : Tree 12 := .close 138 0x42b992b8428782b6b2818271b4802180b297218782b6b194b062b781b480864060a996b8b297b1946072b062b78176516451b4808640b29761a5b19460846072b06254a1b781a48140817651645192a0a6908490b480b1836072b06287a160a996b8b398b297b19764a561a5a685a9837653607285a184a154a1b781a69097808640632060a996b8b197a38764a5a983b183918381737653607287a184a1b781a481a0817081408164519831803192a0a6908490978032708640632096b8b398b197a38761a5a685a983918381737653607287a185a184a1b781a08170814081a971547153716451983197319031803197808640b197a38761a5a685918381737653645387a185a175a184a154a1a471a371a271
private theorem box27686_5_gram910_checked : box27686_5_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram908_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram910_run (by decide +kernel)

def box27686_5_gram908 : Tree 12 := .split 30 0x607263b996b8765386406320607276536472645184906320427321736072408185715471765197803270a983827375a184a17081a471437197317031 1 10 (51654193053203) box27686_5_gram909 box27686_5_gram910
private theorem box27686_5_gram908_checked : box27686_5_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram906_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram908_run box27686_5_gram908_left_eq box27686_5_gram908_right_eq box27686_5_gram909_checked box27686_5_gram910_checked

def box27686_5_gram906 : Tree 12 := .split 25 0xb1838490b398983191838031817387a198409230817387a180318490918032709840b783b083708384738173a07380737081 1 7 (-30288054892223) box27686_5_gram907 box27686_5_gram908
private theorem box27686_5_gram906_checked : box27686_5_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram905_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram906_run box27686_5_gram906_left_eq box27686_5_gram906_right_eq box27686_5_gram907_checked box27686_5_gram908_checked

private def box27686_5_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram905_right.bind (run row27686Orientation.signs 1 0x7183))).map Grid.toRows)
private def box27686_5_gram911_run0 : Option (Grid 12) := box27686_5_gram911_run0Rows.map Grid.ofRows
private theorem box27686_5_gram911_run0_eq : (box27686_5_gram905_right.bind (run row27686Orientation.signs 1 0x7183)) = box27686_5_gram911_run0 := by decide +kernel

private theorem box27686_5_gram911_run : box27686_5_gram905_right.bind (run row27686Orientation.signs 1 0x7183) = box27686_5_gram911_run0 :=
  box27686_5_gram911_run0_eq

def box27686_5_gram911 : Tree 12 := .close 1 0x7183
private theorem box27686_5_gram911_checked : box27686_5_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram911_run (by decide +kernel)

def box27686_5_gram905 : Tree 12 := .split 1 0xa387 3 7 (129554246429301) box27686_5_gram906 box27686_5_gram911
private theorem box27686_5_gram905_checked : box27686_5_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram905_run box27686_5_gram905_left_eq box27686_5_gram905_right_eq box27686_5_gram906_checked box27686_5_gram911_checked

def box27686_5_gram903 : Tree 12 := .split 9 0x807387a17183817387a184717183708387a1 1 10 (39866347068118) box27686_5_gram904 box27686_5_gram905
theorem box27686_5_gram903_checked : box27686_5_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram903_run box27686_5_gram903_left_eq box27686_5_gram903_right_eq box27686_5_gram904_checked box27686_5_gram905_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
