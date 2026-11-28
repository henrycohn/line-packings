module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1300

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52000 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52001 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52002 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 5, 2, 0, 1] 5 16 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52003 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52004 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52005 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52006 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52007 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52008 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52009 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 5, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52010 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52011 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52012 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 5, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52013 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 5, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52014 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 5, 3, 0, 5, 2, 0, 1] 9 511 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52015 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 3, 0, 5, 2, 0, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52016 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52017 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52018 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52019 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (48, 0x75a6c010d1a284845d603896854cb9b502d34a75a6c010d1a284845db75a6c010d1a284845d875a6c010d1a284845d775a6c010d1a284845d9809005124e332977589742ac010d3b2848472823a6c55811a20464f4503ac4128d464910538d742ac010d3b28484606742ac010d3b28484605142aa01117930cef5bb03a6c010d1a2848036344955858456b8c0271624957650098b8c292e844955858456b8c0271723154758099c0c2ace7100c4b291163e923343859d5448c56a840e873849d7450c56a840e938008c855891a4d8edd60849d7450c56a840e93945152858456b8c0286222a54658098b8c2944c22a54658098b8c2949d100869410b73696b347859d5448c56a840e871859d5448c56a840e87223154758099c0c28ea822a54658098b8c2892724957650098b8c2871575a6c010d1a2848463e75a6c010d1a2848463f55197448457c0c054b955197448457c0c054e555197448457c0c054cd1224a01217a30ce998b12a4c01117a38d0e36892154858456b8c0304292154858456b8c0304192154858456b8c03040941d7450c56a840ecb3941d7450c56a840ecb201a0e23053b51484c9f02152850456b8c0022b03a6c010d1a28480367041d5448c56a84084d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52020 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52021 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackHints 5 15 76 [
      (31, 0x1cd6ebd12023227e88683aac010d3b2848503983aac010d3b2848503b30044b31d3526b0b43f1d56e9d92023227e8c21d56e9d92023227e95283aac010d3b284847261cd2cbd220229e7aca61cd2cbd220229e7aca71cd2cbd220229e7aca803093b55c34ae069b2383aac010d3b2848460401850b55c55a66c1d5c44255758455b0c007bb45a13750455b0c0067552292858456b8c04b2152292858456b8c04bd583aac010d3b284850a483aac010d3b284850a630044a31d152676a11454a97440456b8c046c2742b7448c56a840e37d742b7448c56a840e37e54a97440456b8c0468752292858456b8c02a2f01850b55c55a66c30ac0185285dc55a6ac3a7402052bbe8569e2a9d7602052a3ec569e2a9e2b02052bbe8569e2a9c1602052a3ec569e2a9e2c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52022 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (13, 0x288fb56433b608169345a13750455b0c007021cd2ead960341a549571cd2ead960341a5498654a97440456b8c046e71cd2ead960341a549870288fa5e433b60814720288fb56433b60813cb0288fa5e433b6081473aba6c010d1b284845e652292858456b8c028a9aba6c010d1b284846513d22abc9e0121a5e808)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52023 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52024 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 4 11 w = true :=
  ⟨unpackHints 5 15 76 [
      (7, 0x342a0611c812ad3cd94122005128e332d21789742ac010d3b28484727122005124e3329716e7342a0611c812ad3cd95122005124e332971422122005124e3329716b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52025 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52026 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52027 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (36, 0x1a66ead960341a54a055522c01053b38c8e4b6551f7448456c0c050695522c01053b38c8e4de011d6854cb9b502d35155e2c01053a38c8e4a85522c01053b38c8e4b7429f4958456c0c036c022a37650099b8c29aaf5522c01053b38c8e43253236450457c8c06fda53237450457c8c06fa32522a658099b8c29bbf059c4128d464910537001a15758834cd8a599848e6ebd560341a54e2658eee9d52023227e8b958eee9d52023227e8e001046ac1cb95d2c4289a29f7448456c0c05067a29f7448456c0c0506601046ab98b85d332c4b01196838cbac902d3cc5522c01053b38c8e4e001194758cb9c102c5e75326e01055b40c8f2445522c01053b38c8e4b822a37650099b8c29ad2429f4958456c0c036a822a37650099b8c29aca01194128cfbc910535a5522c01053b38c8e43453236450457c8c06fd601194128cfbc910680e01a57740834d58a5cfc1008a951077ddb02541)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52028 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52029 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (14, 0x5522c01053b38c8e4f1429f4958456c0c0369a5522c01053b38c8e44553236450457c8c06fd35522c01053b38c8e4f0429f4958456c0c036a75522c01053b38c8e44453236450457c8c06fd55522c01053b38c8e4ef429f4958456c0c036995522c01053b38c8e44253236450457c8c06fd25522c01053b38c8e4be551f7448456c0c05065)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52030 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52031 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52032 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0x30813758898d18a1250118137588dac10a8635100d7449c55d60c0dfa01057651077c95018df01057548c98d18e9251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52033 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (4, 0x18516508fbc9480635008933390dada0a98df100d54408fbc94c925010095440cb9d9cc1251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52034 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52035 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52036 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52037 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52038 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackHints 5 15 76 [
      (65, 0x1050619499bad41c85301d012095b494cc5eb008943310b9d9d0920901050619499bad41ca801052521878d2ceb2ad302121208fbd14ccb4c10215338899d98a199e612d15500f920464d93612d15500f920464dc301052521878d2ceb2c301052521878d2cecf2f0115212195b40ce198910094530cfbc9106915300548208bbc9cc69800118e11955b41129963008d42310fbc950130700912228d1bd18e934b011915500f9204603c7000d01208fac94c836b00092128cdac10e0361612c974c0bac0c2cd78711898540bbc8c2dd621225001955b388c4025612c974c0bac0c2cdb7612c974c0bac0c2cd8701854229c99d990c72810217448877d14c999d612c974c0bac0c2cdc4010523218bac1d64727019d323051bd1484af200954230c99d9d0bbe90118974c0bac0c283ca01050619499bad40d081281041ac57ca8cdfe6008943310b9d9d0f5bd00052520878d18e83362015212195b40ce19972018e11955b4112996c2015212195b40ce198f2015212195b40ce199b201937584bac0c8e4ef010d01218fbc954c6bd00894530cfbc910640201894129cdbc91045f650812419858d2cee2935091201995b408e7245018548208bbc9cc53ea40a5001955b388c402e2018e11955b4112996f2018e11955b41129975011d3658478d14864ee30054229c99d990c606100d42310fbc9501238200523218bac1d6472b01050619499bad41d9e302121208fbd14cd3e110154230c99d9d0e40301052521878d2ce9db010112228d1bd18e98e1008943310b9d9d0923900092128cdac10e055920050619499bad40d5820050619499bad41da401052521878d2ce8d5e20052521878d2ce9dbd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52039 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (6, 0x105271989ac2ca39a301050a21477cacc97a3010d5741834ceca4dc7041cc010d3a284804060105271989ac2ca114a041cc010d3a28480407)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1300
