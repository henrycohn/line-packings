module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box20212_11_start : Option (Grid 12) := box20212_11_startRows.map Grid.ofRows
private theorem box20212_11_start_eq : (some (angleStart row20212Pattern row20212Cuts (208221114021707, 208590549928640))) = box20212_11_start := by decide +kernel

private def box20212_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_start.bind (run row20212Orientation.signs 32 0x845342538543824365926052405143215021324021402130845392534253924340519341432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130321043218230213032109385ba71214021303210))).map Grid.toRows)
private def box20212_11_gram0_run0 : Option (Grid 12) := box20212_11_gram0_run0Rows.map Grid.ofRows
private theorem box20212_11_gram0_run0_eq : (box20212_11_start.bind (run row20212Orientation.signs 32 0x845342538543824365926052405143215021324021402130845392534253924340519341432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130321043218230213032109385ba71214021303210)) = box20212_11_gram0_run0 := by decide +kernel

private def box20212_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram0_run0.bind (run row20212Orientation.signs 32 0x84534253854382436592605240514321502132402140213084539253425392434051934143215021324021402130425340514321502132402140213042534051432150213240214021304051))).map Grid.toRows)
private def box20212_11_gram0_run32 : Option (Grid 12) := box20212_11_gram0_run32Rows.map Grid.ofRows
private theorem box20212_11_gram0_run32_eq : (box20212_11_gram0_run0.bind (run row20212Orientation.signs 32 0x84534253854382436592605240514321502132402140213084539253425392434051934143215021324021402130425340514321502132402140213042534051432150213240214021304051)) = box20212_11_gram0_run32 := by decide +kernel

private def box20212_11_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram0_run32.bind (run row20212Orientation.signs 6 0x845342538543824365926052))).map Grid.toRows)
private def box20212_11_gram0_run64 : Option (Grid 12) := box20212_11_gram0_run64Rows.map Grid.ofRows
private theorem box20212_11_gram0_run64_eq : (box20212_11_gram0_run32.bind (run row20212Orientation.signs 6 0x845342538543824365926052)) = box20212_11_gram0_run64 := by decide +kernel

private theorem box20212_11_gram0_run : box20212_11_start.bind (run row20212Orientation.signs 70 0x845342538543824365926052405143215021324021402130845392534253924340519341432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130321043218230213032109385ba71214021303210) = box20212_11_gram0_run64 :=
  run_from_eq row20212Orientation.signs 32 38 0x845342538543824365926052405143215021324021402130845392534253924340519341432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130321043218230213032109385ba71214021303210 box20212_11_gram0_run0_eq (run_from_eq row20212Orientation.signs 32 6 0x84534253854382436592605240514321502132402140213084539253425392434051934143215021324021402130425340514321502132402140213042534051432150213240214021304051 box20212_11_gram0_run32_eq (box20212_11_gram0_run64_eq))

private def box20212_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram0_run64 0 0 5 6 (83996604299575) false).map Grid.toRows)
private def box20212_11_gram0_left : Option (Grid 12) := box20212_11_gram0_leftRows.map Grid.ofRows
private theorem box20212_11_gram0_left_eq : splitChild? row20212Orientation.signs box20212_11_gram0_run64 0 0 5 6 (83996604299575) false = box20212_11_gram0_left := by decide +kernel

private def box20212_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram0_run64 0 0 5 6 (83996604299575) true).map Grid.toRows)
private def box20212_11_gram0_right : Option (Grid 12) := box20212_11_gram0_rightRows.map Grid.ofRows
private theorem box20212_11_gram0_right_eq : splitChild? row20212Orientation.signs box20212_11_gram0_run64 0 0 5 6 (83996604299575) true = box20212_11_gram0_right := by decide +kernel

private theorem box20212_11_gram1_run : box20212_11_gram0_left.bind (run row20212Orientation.signs 0 0x0) = box20212_11_gram0_left :=
  run_from_zero row20212Orientation.signs 0 box20212_11_gram0_left

private def box20212_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram0_left 0 0 5 6 (55292382892016) false).map Grid.toRows)
private def box20212_11_gram1_left : Option (Grid 12) := box20212_11_gram1_leftRows.map Grid.ofRows
private theorem box20212_11_gram1_left_eq : splitChild? row20212Orientation.signs box20212_11_gram0_left 0 0 5 6 (55292382892016) false = box20212_11_gram1_left := by decide +kernel

private def box20212_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram0_left 0 0 5 6 (55292382892016) true).map Grid.toRows)
private def box20212_11_gram1_right : Option (Grid 12) := box20212_11_gram1_rightRows.map Grid.ofRows
private theorem box20212_11_gram1_right_eq : splitChild? row20212Orientation.signs box20212_11_gram0_left 0 0 5 6 (55292382892016) true = box20212_11_gram1_right := by decide +kernel

private def box20212_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram1_left.bind (run row20212Orientation.signs 1 0x9265))).map Grid.toRows)
private def box20212_11_gram2_run0 : Option (Grid 12) := box20212_11_gram2_run0Rows.map Grid.ofRows
private theorem box20212_11_gram2_run0_eq : (box20212_11_gram1_left.bind (run row20212Orientation.signs 1 0x9265)) = box20212_11_gram2_run0 := by decide +kernel

private theorem box20212_11_gram2_run : box20212_11_gram1_left.bind (run row20212Orientation.signs 1 0x9265) = box20212_11_gram2_run0 :=
  box20212_11_gram2_run0_eq

private def box20212_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram2_run0 0 0 1 2 (82049989589855) false).map Grid.toRows)
private def box20212_11_gram2_left : Option (Grid 12) := box20212_11_gram2_leftRows.map Grid.ofRows
private theorem box20212_11_gram2_left_eq : splitChild? row20212Orientation.signs box20212_11_gram2_run0 0 0 1 2 (82049989589855) false = box20212_11_gram2_left := by decide +kernel

private def box20212_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram2_run0 0 0 1 2 (82049989589855) true).map Grid.toRows)
private def box20212_11_gram2_right : Option (Grid 12) := box20212_11_gram2_rightRows.map Grid.ofRows
private theorem box20212_11_gram2_right_eq : splitChild? row20212Orientation.signs box20212_11_gram2_run0 0 0 1 2 (82049989589855) true = box20212_11_gram2_right := by decide +kernel

private def box20212_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram2_left.bind (run row20212Orientation.signs 30 0x631063956194609491549054956260529042643240519241502132402140632063988695935442538543914390436152605293425321432150214021))).map Grid.toRows)
private def box20212_11_gram3_run0 : Option (Grid 12) := box20212_11_gram3_run0Rows.map Grid.ofRows
private theorem box20212_11_gram3_run0_eq : (box20212_11_gram2_left.bind (run row20212Orientation.signs 30 0x631063956194609491549054956260529042643240519241502132402140632063988695935442538543914390436152605293425321432150214021)) = box20212_11_gram3_run0 := by decide +kernel

private theorem box20212_11_gram3_run : box20212_11_gram2_left.bind (run row20212Orientation.signs 30 0x631063956194609491549054956260529042643240519241502132402140632063988695935442538543914390436152605293425321432150214021) = box20212_11_gram3_run0 :=
  box20212_11_gram3_run0_eq

def box20212_11_gram3 : Tree 12 := .close 30 0x631063956194609491549054956260529042643240519241502132402140632063988695935442538543914390436152605293425321432150214021
private theorem box20212_11_gram3_checked : box20212_11_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box20212_11_gram3_run (by decide +kernel)

private def box20212_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram2_right.bind (run row20212Orientation.signs 11 0x91439342324040519341432150212130425332404321))).map Grid.toRows)
private def box20212_11_gram4_run0 : Option (Grid 12) := box20212_11_gram4_run0Rows.map Grid.ofRows
private theorem box20212_11_gram4_run0_eq : (box20212_11_gram2_right.bind (run row20212Orientation.signs 11 0x91439342324040519341432150212130425332404321)) = box20212_11_gram4_run0 := by decide +kernel

private theorem box20212_11_gram4_run : box20212_11_gram2_right.bind (run row20212Orientation.signs 11 0x91439342324040519341432150212130425332404321) = box20212_11_gram4_run0 :=
  box20212_11_gram4_run0_eq

private def box20212_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram4_run0 0 0 5 6 (40940272188237) false).map Grid.toRows)
private def box20212_11_gram4_left : Option (Grid 12) := box20212_11_gram4_leftRows.map Grid.ofRows
private theorem box20212_11_gram4_left_eq : splitChild? row20212Orientation.signs box20212_11_gram4_run0 0 0 5 6 (40940272188237) false = box20212_11_gram4_left := by decide +kernel

private def box20212_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram4_run0 0 0 5 6 (40940272188237) true).map Grid.toRows)
private def box20212_11_gram4_right : Option (Grid 12) := box20212_11_gram4_rightRows.map Grid.ofRows
private theorem box20212_11_gram4_right_eq : splitChild? row20212Orientation.signs box20212_11_gram4_run0 0 0 5 6 (40940272188237) true = box20212_11_gram4_right := by decide +kernel

private def box20212_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram4_left.bind (run row20212Orientation.signs 32 0xb265619480439062645160518490619480439062643276b1b6a1645160518490a296639593659065619490629042643260329241632191a66395926561944253b6526452635261526052a942b251934192415321432150212130))).map Grid.toRows)
private def box20212_11_gram5_run0 : Option (Grid 12) := box20212_11_gram5_run0Rows.map Grid.ofRows
private theorem box20212_11_gram5_run0_eq : (box20212_11_gram4_left.bind (run row20212Orientation.signs 32 0xb265619480439062645160518490619480439062643276b1b6a1645160518490a296639593659065619490629042643260329241632191a66395926561944253b6526452635261526052a942b251934192415321432150212130)) = box20212_11_gram5_run0 := by decide +kernel

private def box20212_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram5_run0.bind (run row20212Orientation.signs 13 0xb265619480439062645160518490619480439062643276b1b6a1))).map Grid.toRows)
private def box20212_11_gram5_run32 : Option (Grid 12) := box20212_11_gram5_run32Rows.map Grid.ofRows
private theorem box20212_11_gram5_run32_eq : (box20212_11_gram5_run0.bind (run row20212Orientation.signs 13 0xb265619480439062645160518490619480439062643276b1b6a1)) = box20212_11_gram5_run32 := by decide +kernel

private theorem box20212_11_gram5_run : box20212_11_gram4_left.bind (run row20212Orientation.signs 45 0xb265619480439062645160518490619480439062643276b1b6a1645160518490a296639593659065619490629042643260329241632191a66395926561944253b6526452635261526052a942b251934192415321432150212130) = box20212_11_gram5_run32 :=
  run_from_eq row20212Orientation.signs 32 13 0xb265619480439062645160518490619480439062643276b1b6a1645160518490a296639593659065619490629042643260329241632191a66395926561944253b6526452635261526052a942b251934192415321432150212130 box20212_11_gram5_run0_eq (box20212_11_gram5_run32_eq)

private def box20212_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram5_run32 0 0 1 2 (94180134183330) false).map Grid.toRows)
private def box20212_11_gram5_left : Option (Grid 12) := box20212_11_gram5_leftRows.map Grid.ofRows
private theorem box20212_11_gram5_left_eq : splitChild? row20212Orientation.signs box20212_11_gram5_run32 0 0 1 2 (94180134183330) false = box20212_11_gram5_left := by decide +kernel

private def box20212_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_11_gram5_run32 0 0 1 2 (94180134183330) true).map Grid.toRows)
private def box20212_11_gram5_right : Option (Grid 12) := box20212_11_gram5_rightRows.map Grid.ofRows
private theorem box20212_11_gram5_right_eq : splitChild? row20212Orientation.signs box20212_11_gram5_run32 0 0 1 2 (94180134183330) true = box20212_11_gram5_right := by decide +kernel

private def box20212_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram5_left.bind (run row20212Orientation.signs 32 0x631063a776b5b695619460949154756395625362906261526052a3426532643276a17561a2619241904163216021b980b940b065a1946194a9649164804390626152b0526052a94290426432b6a1b2a1a261425140519241b421632143216021502184903210))).map Grid.toRows)
private def box20212_11_gram6_run0 : Option (Grid 12) := box20212_11_gram6_run0Rows.map Grid.ofRows
private theorem box20212_11_gram6_run0_eq : (box20212_11_gram5_left.bind (run row20212Orientation.signs 32 0x631063a776b5b695619460949154756395625362906261526052a3426532643276a17561a2619241904163216021b980b940b065a1946194a9649164804390626152b0526052a94290426432b6a1b2a1a261425140519241b421632143216021502184903210)) = box20212_11_gram6_run0 := by decide +kernel

private def box20212_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram6_run0.bind (run row20212Orientation.signs 19 0x631063a776b5b695619460949154756395625362906261526052a3426532643276a17561a261))).map Grid.toRows)
private def box20212_11_gram6_run32 : Option (Grid 12) := box20212_11_gram6_run32Rows.map Grid.ofRows
private theorem box20212_11_gram6_run32_eq : (box20212_11_gram6_run0.bind (run row20212Orientation.signs 19 0x631063a776b5b695619460949154756395625362906261526052a3426532643276a17561a261)) = box20212_11_gram6_run32 := by decide +kernel

private theorem box20212_11_gram6_run : box20212_11_gram5_left.bind (run row20212Orientation.signs 51 0x631063a776b5b695619460949154756395625362906261526052a3426532643276a17561a2619241904163216021b980b940b065a1946194a9649164804390626152b0526052a94290426432b6a1b2a1a261425140519241b421632143216021502184903210) = box20212_11_gram6_run32 :=
  run_from_eq row20212Orientation.signs 32 19 0x631063a776b5b695619460949154756395625362906261526052a3426532643276a17561a2619241904163216021b980b940b065a1946194a9649164804390626152b0526052a94290426432b6a1b2a1a261425140519241b421632143216021502184903210 box20212_11_gram6_run0_eq (box20212_11_gram6_run32_eq)

def box20212_11_gram6 : Tree 12 := .close 51 0x631063a776b5b695619460949154756395625362906261526052a3426532643276a17561a2619241904163216021b980b940b065a1946194a9649164804390626152b0526052a94290426432b6a1b2a1a261425140519241b421632143216021502184903210
private theorem box20212_11_gram6_checked : box20212_11_gram6.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box20212_11_gram6_run (by decide +kernel)

private def box20212_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram5_right.bind (run row20212Orientation.signs 32 0xb695b67576a47483756387426532643276a16321532143218490b9803240213075b674a676b5b695b0656194756372637163804390626152b05265326432b6a176a1b2a17561a2614251405192419041632153214321602150218490b980b94032402130321063959365b06590656194609493549054804390626152b0526052914264324251405163215321432160215021849021303210))).map Grid.toRows)
private def box20212_11_gram7_run0 : Option (Grid 12) := box20212_11_gram7_run0Rows.map Grid.ofRows
private theorem box20212_11_gram7_run0_eq : (box20212_11_gram5_right.bind (run row20212Orientation.signs 32 0xb695b67576a47483756387426532643276a16321532143218490b9803240213075b674a676b5b695b0656194756372637163804390626152b05265326432b6a176a1b2a17561a2614251405192419041632153214321602150218490b980b94032402130321063959365b06590656194609493549054804390626152b0526052914264324251405163215321432160215021849021303210)) = box20212_11_gram7_run0 := by decide +kernel

private def box20212_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram7_run0.bind (run row20212Orientation.signs 32 0xb695b67576a47483756387426532643276a16321532143218490b9803240213075b674a676b5b695b0656194756372637163804390626152b05265326432b6a176a1b2a17561a26142514051924190416321532143216021))).map Grid.toRows)
private def box20212_11_gram7_run32 : Option (Grid 12) := box20212_11_gram7_run32Rows.map Grid.ofRows
private theorem box20212_11_gram7_run32_eq : (box20212_11_gram7_run0.bind (run row20212Orientation.signs 32 0xb695b67576a47483756387426532643276a16321532143218490b9803240213075b674a676b5b695b0656194756372637163804390626152b05265326432b6a176a1b2a17561a26142514051924190416321532143216021)) = box20212_11_gram7_run32 := by decide +kernel

private def box20212_11_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram7_run32.bind (run row20212Orientation.signs 12 0xb695b67576a47483756387426532643276a1632153214321))).map Grid.toRows)
private def box20212_11_gram7_run64 : Option (Grid 12) := box20212_11_gram7_run64Rows.map Grid.ofRows
private theorem box20212_11_gram7_run64_eq : (box20212_11_gram7_run32.bind (run row20212Orientation.signs 12 0xb695b67576a47483756387426532643276a1632153214321)) = box20212_11_gram7_run64 := by decide +kernel

private theorem box20212_11_gram7_run : box20212_11_gram5_right.bind (run row20212Orientation.signs 76 0xb695b67576a47483756387426532643276a16321532143218490b9803240213075b674a676b5b695b0656194756372637163804390626152b05265326432b6a176a1b2a17561a2614251405192419041632153214321602150218490b980b94032402130321063959365b06590656194609493549054804390626152b0526052914264324251405163215321432160215021849021303210) = box20212_11_gram7_run64 :=
  run_from_eq row20212Orientation.signs 32 44 0xb695b67576a47483756387426532643276a16321532143218490b9803240213075b674a676b5b695b0656194756372637163804390626152b05265326432b6a176a1b2a17561a2614251405192419041632153214321602150218490b980b94032402130321063959365b06590656194609493549054804390626152b0526052914264324251405163215321432160215021849021303210 box20212_11_gram7_run0_eq (run_from_eq row20212Orientation.signs 32 12 0xb695b67576a47483756387426532643276a16321532143218490b9803240213075b674a676b5b695b0656194756372637163804390626152b05265326432b6a176a1b2a17561a26142514051924190416321532143216021 box20212_11_gram7_run32_eq (box20212_11_gram7_run64_eq))

def box20212_11_gram7 : Tree 12 := .close 76 0xb695b67576a47483756387426532643276a16321532143218490b9803240213075b674a676b5b695b0656194756372637163804390626152b05265326432b6a176a1b2a17561a2614251405192419041632153214321602150218490b980b94032402130321063959365b06590656194609493549054804390626152b0526052914264324251405163215321432160215021849021303210
private theorem box20212_11_gram7_checked : box20212_11_gram7.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box20212_11_gram7_run (by decide +kernel)

def box20212_11_gram5 : Tree 12 := .split 45 0xb265619480439062645160518490619480439062643276b1b6a1645160518490a296639593659065619490629042643260329241632191a66395926561944253b6526452635261526052a942b251934192415321432150212130 1 2 (94180134183330) box20212_11_gram6 box20212_11_gram7
private theorem box20212_11_gram5_checked : box20212_11_gram5.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box20212_11_gram5_run box20212_11_gram5_left_eq box20212_11_gram5_right_eq box20212_11_gram6_checked box20212_11_gram7_checked

private def box20212_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram4_right.bind (run row20212Orientation.signs 8 0x90659054956290626052924150212130))).map Grid.toRows)
private def box20212_11_gram8_run0 : Option (Grid 12) := box20212_11_gram8_run0Rows.map Grid.ofRows
private theorem box20212_11_gram8_run0_eq : (box20212_11_gram4_right.bind (run row20212Orientation.signs 8 0x90659054956290626052924150212130)) = box20212_11_gram8_run0 := by decide +kernel

private theorem box20212_11_gram8_run : box20212_11_gram4_right.bind (run row20212Orientation.signs 8 0x90659054956290626052924150212130) = box20212_11_gram8_run0 :=
  box20212_11_gram8_run0_eq

def box20212_11_gram8 : Tree 12 := .close 8 0x90659054956290626052924150212130
private theorem box20212_11_gram8_checked : box20212_11_gram8.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box20212_11_gram8_run (by decide +kernel)

def box20212_11_gram4 : Tree 12 := .split 11 0x91439342324040519341432150212130425332404321 5 6 (40940272188237) box20212_11_gram5 box20212_11_gram8
private theorem box20212_11_gram4_checked : box20212_11_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box20212_11_gram4_run box20212_11_gram4_left_eq box20212_11_gram4_right_eq box20212_11_gram5_checked box20212_11_gram8_checked

def box20212_11_gram2 : Tree 12 := .split 1 0x9265 1 2 (82049989589855) box20212_11_gram3 box20212_11_gram4
private theorem box20212_11_gram2_checked : box20212_11_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box20212_11_gram2_run box20212_11_gram2_left_eq box20212_11_gram2_right_eq box20212_11_gram3_checked box20212_11_gram4_checked

private def box20212_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram1_right.bind (run row20212Orientation.signs 5 0x95629241914393429265))).map Grid.toRows)
private def box20212_11_gram9_run0 : Option (Grid 12) := box20212_11_gram9_run0Rows.map Grid.ofRows
private theorem box20212_11_gram9_run0_eq : (box20212_11_gram1_right.bind (run row20212Orientation.signs 5 0x95629241914393429265)) = box20212_11_gram9_run0 := by decide +kernel

private theorem box20212_11_gram9_run : box20212_11_gram1_right.bind (run row20212Orientation.signs 5 0x95629241914393429265) = box20212_11_gram9_run0 :=
  box20212_11_gram9_run0_eq

def box20212_11_gram9 : Tree 12 := .close 5 0x95629241914393429265
private theorem box20212_11_gram9_checked : box20212_11_gram9.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_11_gram9_run (by decide +kernel)

def box20212_11_gram1 : Tree 12 := .split 0 0x0 5 6 (55292382892016) box20212_11_gram2 box20212_11_gram9
private theorem box20212_11_gram1_checked : box20212_11_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_11_gram1_run box20212_11_gram1_left_eq box20212_11_gram1_right_eq box20212_11_gram2_checked box20212_11_gram9_checked

private def box20212_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_11_gram0_right.bind (run row20212Orientation.signs 10 0x6054648386438652645263524321324021306320))).map Grid.toRows)
private def box20212_11_gram10_run0 : Option (Grid 12) := box20212_11_gram10_run0Rows.map Grid.ofRows
private theorem box20212_11_gram10_run0_eq : (box20212_11_gram0_right.bind (run row20212Orientation.signs 10 0x6054648386438652645263524321324021306320)) = box20212_11_gram10_run0 := by decide +kernel

private theorem box20212_11_gram10_run : box20212_11_gram0_right.bind (run row20212Orientation.signs 10 0x6054648386438652645263524321324021306320) = box20212_11_gram10_run0 :=
  box20212_11_gram10_run0_eq

def box20212_11_gram10 : Tree 12 := .close 10 0x6054648386438652645263524321324021306320
private theorem box20212_11_gram10_checked : box20212_11_gram10.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_11_gram10_run (by decide +kernel)

def box20212_11_gram0 : Tree 12 := .split 70 0x845342538543824365926052405143215021324021402130845392534253924340519341432150213240214021304253405143215021324021402130425340514321502132402140213040514321502132402140213042534051432150213240214021304253405143215021324021304253432132402130321043218230213032109385ba71214021303210 5 6 (83996604299575) box20212_11_gram1 box20212_11_gram10
private theorem box20212_11_gram0_checked : box20212_11_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_11_start = true :=
  Tree.checkToFrom_split_eq box20212_11_gram0_run box20212_11_gram0_left_eq box20212_11_gram0_right_eq box20212_11_gram1_checked box20212_11_gram10_checked

def box20212_11 : CoherenceTree 12 := .box box20212_11_gram0

theorem box20212_11_checked : box20212_11.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box20212_11_gram0)
    box20212_11_start_eq box20212_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
