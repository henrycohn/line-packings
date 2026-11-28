module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box16955_12_start : Option (Grid 12) := box16955_12_startRows.map Grid.ofRows
private theorem box16955_12_start_eq : (some (angleStart row16955Pattern row16955Cuts (208590549928640, 208959985835573))) = box16955_12_start := by decide +kernel

private def box16955_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_start.bind (run row16955Orientation.signs 5 0xa8b66542504240212140))).map Grid.toRows)
private def box16955_12_gram0_run0 : Option (Grid 12) := box16955_12_gram0_run0Rows.map Grid.ofRows
private theorem box16955_12_gram0_run0_eq : (box16955_12_start.bind (run row16955Orientation.signs 5 0xa8b66542504240212140)) = box16955_12_gram0_run0 := by decide +kernel

private theorem box16955_12_gram0_run : box16955_12_start.bind (run row16955Orientation.signs 5 0xa8b66542504240212140) = box16955_12_gram0_run0 :=
  box16955_12_gram0_run0_eq

private def box16955_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram0_run0 0 0 0 4 (70338764446860) false).map Grid.toRows)
private def box16955_12_gram0_left : Option (Grid 12) := box16955_12_gram0_leftRows.map Grid.ofRows
private theorem box16955_12_gram0_left_eq : splitChild? row16955Orientation.signs box16955_12_gram0_run0 0 0 0 4 (70338764446860) false = box16955_12_gram0_left := by decide +kernel

private def box16955_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram0_run0 0 0 0 4 (70338764446860) true).map Grid.toRows)
private def box16955_12_gram0_right : Option (Grid 12) := box16955_12_gram0_rightRows.map Grid.ofRows
private theorem box16955_12_gram0_right_eq : splitChild? row16955Orientation.signs box16955_12_gram0_run0 0 0 0 4 (70338764446860) true = box16955_12_gram0_right := by decide +kernel

private def box16955_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram0_left.bind (run row16955Orientation.signs 1 0x7064))).map Grid.toRows)
private def box16955_12_gram1_run0 : Option (Grid 12) := box16955_12_gram1_run0Rows.map Grid.ofRows
private theorem box16955_12_gram1_run0_eq : (box16955_12_gram0_left.bind (run row16955Orientation.signs 1 0x7064)) = box16955_12_gram1_run0 := by decide +kernel

private theorem box16955_12_gram1_run : box16955_12_gram0_left.bind (run row16955Orientation.signs 1 0x7064) = box16955_12_gram1_run0 :=
  box16955_12_gram1_run0_eq

private def box16955_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram1_run0 0 0 0 4 (49010528274594) false).map Grid.toRows)
private def box16955_12_gram1_left : Option (Grid 12) := box16955_12_gram1_leftRows.map Grid.ofRows
private theorem box16955_12_gram1_left_eq : splitChild? row16955Orientation.signs box16955_12_gram1_run0 0 0 0 4 (49010528274594) false = box16955_12_gram1_left := by decide +kernel

private def box16955_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram1_run0 0 0 0 4 (49010528274594) true).map Grid.toRows)
private def box16955_12_gram1_right : Option (Grid 12) := box16955_12_gram1_rightRows.map Grid.ofRows
private theorem box16955_12_gram1_right_eq : splitChild? row16955Orientation.signs box16955_12_gram1_run0 0 0 0 4 (49010528274594) true = box16955_12_gram1_right := by decide +kernel

private def box16955_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram1_left.bind (run row16955Orientation.signs 12 0xb5a6b3868071659094606340b09650966072a14270424310))).map Grid.toRows)
private def box16955_12_gram2_run0 : Option (Grid 12) := box16955_12_gram2_run0Rows.map Grid.ofRows
private theorem box16955_12_gram2_run0_eq : (box16955_12_gram1_left.bind (run row16955Orientation.signs 12 0xb5a6b3868071659094606340b09650966072a14270424310)) = box16955_12_gram2_run0 := by decide +kernel

private theorem box16955_12_gram2_run : box16955_12_gram1_left.bind (run row16955Orientation.signs 12 0xb5a6b3868071659094606340b09650966072a14270424310) = box16955_12_gram2_run0 :=
  box16955_12_gram2_run0_eq

private def box16955_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram2_run0 0 0 0 4 (38346410188461) false).map Grid.toRows)
private def box16955_12_gram2_left : Option (Grid 12) := box16955_12_gram2_leftRows.map Grid.ofRows
private theorem box16955_12_gram2_left_eq : splitChild? row16955Orientation.signs box16955_12_gram2_run0 0 0 0 4 (38346410188461) false = box16955_12_gram2_left := by decide +kernel

private def box16955_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram2_run0 0 0 0 4 (38346410188461) true).map Grid.toRows)
private def box16955_12_gram2_right : Option (Grid 12) := box16955_12_gram2_rightRows.map Grid.ofRows
private theorem box16955_12_gram2_right_eq : splitChild? row16955Orientation.signs box16955_12_gram2_run0 0 0 0 4 (38346410188461) true = box16955_12_gram2_right := by decide +kernel

private def box16955_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram2_left.bind (run row16955Orientation.signs 32 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b2958072b5626542b042b690b4909760b460b24054ba82b6a0b6b086b295b594b042b690b490b46094609260b2409240b2959043b042b490b5609460b2959043b0425042b490b290b560946092605497b086b2957164b0839043976094609260b0a65096b386a086904380726072614270428271a041946063409240614021404310))).map Grid.toRows)
private def box16955_12_gram3_run0 : Option (Grid 12) := box16955_12_gram3_run0Rows.map Grid.ofRows
private theorem box16955_12_gram3_run0_eq : (box16955_12_gram2_left.bind (run row16955Orientation.signs 32 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b2958072b5626542b042b690b4909760b460b24054ba82b6a0b6b086b295b594b042b690b490b46094609260b2409240b2959043b042b490b5609460b2959043b0425042b490b290b560946092605497b086b2957164b0839043976094609260b0a65096b386a086904380726072614270428271a041946063409240614021404310)) = box16955_12_gram3_run0 := by decide +kernel

private def box16955_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram3_run0.bind (run row16955Orientation.signs 32 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b2958072b5626542b042b690b4909760b460b24054ba82b6a0b6b086b295b594b042b690b490b46094609260b2409240b2959043b042b490b5609460b2959043b042))).map Grid.toRows)
private def box16955_12_gram3_run32 : Option (Grid 12) := box16955_12_gram3_run32Rows.map Grid.ofRows
private theorem box16955_12_gram3_run32_eq : (box16955_12_gram3_run0.bind (run row16955Orientation.signs 32 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b2958072b5626542b042b690b4909760b460b24054ba82b6a0b6b086b295b594b042b690b490b46094609260b2409240b2959043b042b490b5609460b2959043b042)) = box16955_12_gram3_run32 := by decide +kernel

private def box16955_12_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram3_run32.bind (run row16955Orientation.signs 32 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b295))).map Grid.toRows)
private def box16955_12_gram3_run64 : Option (Grid 12) := box16955_12_gram3_run64Rows.map Grid.ofRows
private theorem box16955_12_gram3_run64_eq : (box16955_12_gram3_run32.bind (run row16955Orientation.signs 32 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b295)) = box16955_12_gram3_run64 := by decide +kernel

private def box16955_12_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram3_run64.bind (run row16955Orientation.signs 29 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295))).map Grid.toRows)
private def box16955_12_gram3_run96 : Option (Grid 12) := box16955_12_gram3_run96Rows.map Grid.ofRows
private theorem box16955_12_gram3_run96_eq : (box16955_12_gram3_run64.bind (run row16955Orientation.signs 29 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295)) = box16955_12_gram3_run96 := by decide +kernel

private theorem box16955_12_gram3_run : box16955_12_gram2_left.bind (run row16955Orientation.signs 125 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b2958072b5626542b042b690b4909760b460b24054ba82b6a0b6b086b295b594b042b690b490b46094609260b2409240b2959043b042b490b5609460b2959043b0425042b490b290b560946092605497b086b2957164b0839043976094609260b0a65096b386a086904380726072614270428271a041946063409240614021404310) = box16955_12_gram3_run96 :=
  run_from_eq row16955Orientation.signs 32 93 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b2958072b5626542b042b690b4909760b460b24054ba82b6a0b6b086b295b594b042b690b490b46094609260b2409240b2959043b042b490b5609460b2959043b0425042b490b290b560946092605497b086b2957164b0839043976094609260b0a65096b386a086904380726072614270428271a041946063409240614021404310 box16955_12_gram3_run0_eq (run_from_eq row16955Orientation.signs 32 61 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b2958072b5626542b042b690b4909760b460b24054ba82b6a0b6b086b295b594b042b690b490b46094609260b2409240b2959043b042b490b5609460b2959043b042 box16955_12_gram3_run32_eq (run_from_eq row16955Orientation.signs 32 29 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b295 box16955_12_gram3_run64_eq (box16955_12_gram3_run96_eq)))

def box16955_12_gram3 : Tree 12 := .close 125 0xb485b475847585b4b5a484b2b4a28472b562756254626542b781b6906590b490857082708460b26085ba54bab18782b680b65096b086b795b295b095b1a4a25492549043b562756265425042b690b490b4609460b240a14054ba50b95497b0869043b56275626542b042b690b490b460b24054ba80b6b086b2958072b5626542b042b690b4909760b460b24054ba82b6a0b6b086b295b594b042b690b490b46094609260b2409240b2959043b042b490b5609460b2959043b0425042b490b290b560946092605497b086b2957164b0839043976094609260b0a65096b386a086904380726072614270428271a041946063409240614021404310
private theorem box16955_12_gram3_checked : box16955_12_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_12_gram3_run (by decide +kernel)

private def box16955_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram2_right.bind (run row16955Orientation.signs 32 0x543254ba53b932b8b487b387b795b295b783b583856275626542b34284328271b49097609260924085b9549782b6b086b295b06598747164b583b283b08390437562b34285328432857182716590b49097608560946092606140843085ba5096b295b06585947164b0838073b563924390436172607265427342634271426142704250428432543251328271946063409240324021404310))).map Grid.toRows)
private def box16955_12_gram4_run0 : Option (Grid 12) := box16955_12_gram4_run0Rows.map Grid.ofRows
private theorem box16955_12_gram4_run0_eq : (box16955_12_gram2_right.bind (run row16955Orientation.signs 32 0x543254ba53b932b8b487b387b795b295b783b583856275626542b34284328271b49097609260924085b9549782b6b086b295b06598747164b583b283b08390437562b34285328432857182716590b49097608560946092606140843085ba5096b295b06585947164b0838073b563924390436172607265427342634271426142704250428432543251328271946063409240324021404310)) = box16955_12_gram4_run0 := by decide +kernel

private def box16955_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram4_run0.bind (run row16955Orientation.signs 32 0x543254ba53b932b8b487b387b795b295b783b583856275626542b34284328271b49097609260924085b9549782b6b086b295b06598747164b583b283b08390437562b34285328432857182716590b4909760856094609260))).map Grid.toRows)
private def box16955_12_gram4_run32 : Option (Grid 12) := box16955_12_gram4_run32Rows.map Grid.ofRows
private theorem box16955_12_gram4_run32_eq : (box16955_12_gram4_run0.bind (run row16955Orientation.signs 32 0x543254ba53b932b8b487b387b795b295b783b583856275626542b34284328271b49097609260924085b9549782b6b086b295b06598747164b583b283b08390437562b34285328432857182716590b4909760856094609260)) = box16955_12_gram4_run32 := by decide +kernel

private def box16955_12_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram4_run32.bind (run row16955Orientation.signs 12 0x543254ba53b932b8b487b387b795b295b783b58385627562))).map Grid.toRows)
private def box16955_12_gram4_run64 : Option (Grid 12) := box16955_12_gram4_run64Rows.map Grid.ofRows
private theorem box16955_12_gram4_run64_eq : (box16955_12_gram4_run32.bind (run row16955Orientation.signs 12 0x543254ba53b932b8b487b387b795b295b783b58385627562)) = box16955_12_gram4_run64 := by decide +kernel

private theorem box16955_12_gram4_run : box16955_12_gram2_right.bind (run row16955Orientation.signs 76 0x543254ba53b932b8b487b387b795b295b783b583856275626542b34284328271b49097609260924085b9549782b6b086b295b06598747164b583b283b08390437562b34285328432857182716590b49097608560946092606140843085ba5096b295b06585947164b0838073b563924390436172607265427342634271426142704250428432543251328271946063409240324021404310) = box16955_12_gram4_run64 :=
  run_from_eq row16955Orientation.signs 32 44 0x543254ba53b932b8b487b387b795b295b783b583856275626542b34284328271b49097609260924085b9549782b6b086b295b06598747164b583b283b08390437562b34285328432857182716590b49097608560946092606140843085ba5096b295b06585947164b0838073b563924390436172607265427342634271426142704250428432543251328271946063409240324021404310 box16955_12_gram4_run0_eq (run_from_eq row16955Orientation.signs 32 12 0x543254ba53b932b8b487b387b795b295b783b583856275626542b34284328271b49097609260924085b9549782b6b086b295b06598747164b583b283b08390437562b34285328432857182716590b4909760856094609260 box16955_12_gram4_run32_eq (box16955_12_gram4_run64_eq))

def box16955_12_gram4 : Tree 12 := .close 76 0x543254ba53b932b8b487b387b795b295b783b583856275626542b34284328271b49097609260924085b9549782b6b086b295b06598747164b583b283b08390437562b34285328432857182716590b49097608560946092606140843085ba5096b295b06585947164b0838073b563924390436172607265427342634271426142704250428432543251328271946063409240324021404310
private theorem box16955_12_gram4_checked : box16955_12_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_12_gram4_run (by decide +kernel)

def box16955_12_gram2 : Tree 12 := .split 12 0xb5a6b3868071659094606340b09650966072a14270424310 0 4 (38346410188461) box16955_12_gram3 box16955_12_gram4
private theorem box16955_12_gram2_checked : box16955_12_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_12_gram2_run box16955_12_gram2_left_eq box16955_12_gram2_right_eq box16955_12_gram3_checked box16955_12_gram4_checked

private def box16955_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram1_right.bind (run row16955Orientation.signs 28 0x5497b295b2839243904382719760946092607164b493b5639043614265909460b397b0965096617260727342634270425042324021404310))).map Grid.toRows)
private def box16955_12_gram5_run0 : Option (Grid 12) := box16955_12_gram5_run0Rows.map Grid.ofRows
private theorem box16955_12_gram5_run0_eq : (box16955_12_gram1_right.bind (run row16955Orientation.signs 28 0x5497b295b2839243904382719760946092607164b493b5639043614265909460b397b0965096617260727342634270425042324021404310)) = box16955_12_gram5_run0 := by decide +kernel

private theorem box16955_12_gram5_run : box16955_12_gram1_right.bind (run row16955Orientation.signs 28 0x5497b295b2839243904382719760946092607164b493b5639043614265909460b397b0965096617260727342634270425042324021404310) = box16955_12_gram5_run0 :=
  box16955_12_gram5_run0_eq

private def box16955_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram5_run0 0 0 0 4 (59674646360727) false).map Grid.toRows)
private def box16955_12_gram5_left : Option (Grid 12) := box16955_12_gram5_leftRows.map Grid.ofRows
private theorem box16955_12_gram5_left_eq : splitChild? row16955Orientation.signs box16955_12_gram5_run0 0 0 0 4 (59674646360727) false = box16955_12_gram5_left := by decide +kernel

private def box16955_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram5_run0 0 0 0 4 (59674646360727) true).map Grid.toRows)
private def box16955_12_gram5_right : Option (Grid 12) := box16955_12_gram5_rightRows.map Grid.ofRows
private theorem box16955_12_gram5_right_eq : splitChild? row16955Orientation.signs box16955_12_gram5_run0 0 0 0 4 (59674646360727) true = box16955_12_gram5_right := by decide +kernel

private def box16955_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram5_left.bind (run row16955Orientation.signs 32 0x824384b2b482847284328271b490b4609460b24082b6b086b295b0657164b493b283b0838073b5639243904360726542b342734263426142704254328132827194609260324021404310))).map Grid.toRows)
private def box16955_12_gram6_run0 : Option (Grid 12) := box16955_12_gram6_run0Rows.map Grid.ofRows
private theorem box16955_12_gram6_run0_eq : (box16955_12_gram5_left.bind (run row16955Orientation.signs 32 0x824384b2b482847284328271b490b4609460b24082b6b086b295b0657164b493b283b0838073b5639243904360726542b342734263426142704254328132827194609260324021404310)) = box16955_12_gram6_run0 := by decide +kernel

private def box16955_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram6_run0.bind (run row16955Orientation.signs 5 0x824384b2b48284728432))).map Grid.toRows)
private def box16955_12_gram6_run32 : Option (Grid 12) := box16955_12_gram6_run32Rows.map Grid.ofRows
private theorem box16955_12_gram6_run32_eq : (box16955_12_gram6_run0.bind (run row16955Orientation.signs 5 0x824384b2b48284728432)) = box16955_12_gram6_run32 := by decide +kernel

private theorem box16955_12_gram6_run : box16955_12_gram5_left.bind (run row16955Orientation.signs 37 0x824384b2b482847284328271b490b4609460b24082b6b086b295b0657164b493b283b0838073b5639243904360726542b342734263426142704254328132827194609260324021404310) = box16955_12_gram6_run32 :=
  run_from_eq row16955Orientation.signs 32 5 0x824384b2b482847284328271b490b4609460b24082b6b086b295b0657164b493b283b0838073b5639243904360726542b342734263426142704254328132827194609260324021404310 box16955_12_gram6_run0_eq (box16955_12_gram6_run32_eq)

def box16955_12_gram6 : Tree 12 := .close 37 0x824384b2b482847284328271b490b4609460b24082b6b086b295b0657164b493b283b0838073b5639243904360726542b342734263426142704254328132827194609260324021404310
private theorem box16955_12_gram6_checked : box16955_12_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box16955_12_gram6_run (by decide +kernel)

private def box16955_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram5_right.bind (run row16955Orientation.signs 25 0xb182b142b432b13281328271b140b396b186b086b295b493b283b083b5639243b34281328032827194606340324021404310))).map Grid.toRows)
private def box16955_12_gram7_run0 : Option (Grid 12) := box16955_12_gram7_run0Rows.map Grid.ofRows
private theorem box16955_12_gram7_run0_eq : (box16955_12_gram5_right.bind (run row16955Orientation.signs 25 0xb182b142b432b13281328271b140b396b186b086b295b493b283b083b5639243b34281328032827194606340324021404310)) = box16955_12_gram7_run0 := by decide +kernel

private theorem box16955_12_gram7_run : box16955_12_gram5_right.bind (run row16955Orientation.signs 25 0xb182b142b432b13281328271b140b396b186b086b295b493b283b083b5639243b34281328032827194606340324021404310) = box16955_12_gram7_run0 :=
  box16955_12_gram7_run0_eq

def box16955_12_gram7 : Tree 12 := .close 25 0xb182b142b432b13281328271b140b396b186b086b295b493b283b083b5639243b34281328032827194606340324021404310
private theorem box16955_12_gram7_checked : box16955_12_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box16955_12_gram7_run (by decide +kernel)

def box16955_12_gram5 : Tree 12 := .split 28 0x5497b295b2839243904382719760946092607164b493b5639043614265909460b397b0965096617260727342634270425042324021404310 0 4 (59674646360727) box16955_12_gram6 box16955_12_gram7
private theorem box16955_12_gram5_checked : box16955_12_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box16955_12_gram5_run box16955_12_gram5_left_eq box16955_12_gram5_right_eq box16955_12_gram6_checked box16955_12_gram7_checked

def box16955_12_gram1 : Tree 12 := .split 1 0x7064 0 4 (49010528274594) box16955_12_gram2 box16955_12_gram5
private theorem box16955_12_gram1_checked : box16955_12_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_12_gram1_run box16955_12_gram1_left_eq box16955_12_gram1_right_eq box16955_12_gram2_checked box16955_12_gram5_checked

private def box16955_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram0_right.bind (run row16955Orientation.signs 28 0xb29592647164b493b563614270429460634021404310b3979231402165902140706492549143617271426042504240219460324021404310))).map Grid.toRows)
private def box16955_12_gram8_run0 : Option (Grid 12) := box16955_12_gram8_run0Rows.map Grid.ofRows
private theorem box16955_12_gram8_run0_eq : (box16955_12_gram0_right.bind (run row16955Orientation.signs 28 0xb29592647164b493b563614270429460634021404310b3979231402165902140706492549143617271426042504240219460324021404310)) = box16955_12_gram8_run0 := by decide +kernel

private theorem box16955_12_gram8_run : box16955_12_gram0_right.bind (run row16955Orientation.signs 28 0xb29592647164b493b563614270429460634021404310b3979231402165902140706492549143617271426042504240219460324021404310) = box16955_12_gram8_run0 :=
  box16955_12_gram8_run0_eq

private def box16955_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram8_run0 0 0 0 4 (85360745839256) false).map Grid.toRows)
private def box16955_12_gram8_left : Option (Grid 12) := box16955_12_gram8_leftRows.map Grid.ofRows
private theorem box16955_12_gram8_left_eq : splitChild? row16955Orientation.signs box16955_12_gram8_run0 0 0 0 4 (85360745839256) false = box16955_12_gram8_left := by decide +kernel

private def box16955_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_12_gram8_run0 0 0 0 4 (85360745839256) true).map Grid.toRows)
private def box16955_12_gram8_right : Option (Grid 12) := box16955_12_gram8_rightRows.map Grid.ofRows
private theorem box16955_12_gram8_right_eq : splitChild? row16955Orientation.signs box16955_12_gram8_run0 0 0 0 4 (85360745839256) true = box16955_12_gram8_right := by decide +kernel

private def box16955_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram8_left.bind (run row16955Orientation.signs 20 0x32b8b39782b6b386b795b295b283b5637562b3427342634282719231976063403240914021404310))).map Grid.toRows)
private def box16955_12_gram9_run0 : Option (Grid 12) := box16955_12_gram9_run0Rows.map Grid.ofRows
private theorem box16955_12_gram9_run0_eq : (box16955_12_gram8_left.bind (run row16955Orientation.signs 20 0x32b8b39782b6b386b795b295b283b5637562b3427342634282719231976063403240914021404310)) = box16955_12_gram9_run0 := by decide +kernel

private theorem box16955_12_gram9_run : box16955_12_gram8_left.bind (run row16955Orientation.signs 20 0x32b8b39782b6b386b795b295b283b5637562b3427342634282719231976063403240914021404310) = box16955_12_gram9_run0 :=
  box16955_12_gram9_run0_eq

def box16955_12_gram9 : Tree 12 := .close 20 0x32b8b39782b6b386b795b295b283b5637562b3427342634282719231976063403240914021404310
private theorem box16955_12_gram9_checked : box16955_12_gram9.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box16955_12_gram9_run (by decide +kernel)

private def box16955_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_12_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b295b283b5639243827163403240214043103210))).map Grid.toRows)
private def box16955_12_gram10_run0 : Option (Grid 12) := box16955_12_gram10_run0Rows.map Grid.ofRows
private theorem box16955_12_gram10_run0_eq : (box16955_12_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b295b283b5639243827163403240214043103210)) = box16955_12_gram10_run0 := by decide +kernel

private theorem box16955_12_gram10_run : box16955_12_gram8_right.bind (run row16955Orientation.signs 13 0x32b8b396b386b295b283b5639243827163403240214043103210) = box16955_12_gram10_run0 :=
  box16955_12_gram10_run0_eq

def box16955_12_gram10 : Tree 12 := .close 13 0x32b8b396b386b295b283b5639243827163403240214043103210
private theorem box16955_12_gram10_checked : box16955_12_gram10.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box16955_12_gram10_run (by decide +kernel)

def box16955_12_gram8 : Tree 12 := .split 28 0xb29592647164b493b563614270429460634021404310b3979231402165902140706492549143617271426042504240219460324021404310 0 4 (85360745839256) box16955_12_gram9 box16955_12_gram10
private theorem box16955_12_gram8_checked : box16955_12_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_12_gram8_run box16955_12_gram8_left_eq box16955_12_gram8_right_eq box16955_12_gram9_checked box16955_12_gram10_checked

def box16955_12_gram0 : Tree 12 := .split 5 0xa8b66542504240212140 0 4 (70338764446860) box16955_12_gram1 box16955_12_gram8
private theorem box16955_12_gram0_checked : box16955_12_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_12_start = true :=
  Tree.checkToFrom_split_eq box16955_12_gram0_run box16955_12_gram0_left_eq box16955_12_gram0_right_eq box16955_12_gram1_checked box16955_12_gram8_checked

def box16955_12 : CoherenceTree 12 := .box box16955_12_gram0

theorem box16955_12_checked : box16955_12.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box16955_12_gram0)
    box16955_12_start_eq box16955_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
