module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0200

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackHints 4 16 72 [
      (59, 0x899d52004d449527ca6008a71852442a29b0899d52004d449539748090e200d365140b1e8008a408d2651d0a5da19d32004d441527756008a71852442a2baf02046aca0e595b2acb6008a8185243ea2e78809127180a232b38268090e200d365140b20899d52004d449527c96008a71852442a299a71a152004d44954a176008a71852442a39ce6008a71852442a299471a152004d44953c8e899d52004d449539736008a71852442a299b619d520050449529a36008a71852442a39cf5008c408d474e11a598090e200d365140b1d71a152004d44952e0d30048730945467339a6008a71852442a2b67638804ce8682c686b0819d44080c22a43e49819d44080c22a439bf30048a309253e32b186008a71852442a2b60409528180c23ab86ef819d44080c22a43cd0100ce92894626239a930048a309253e32b1b6008a8185243ea2e6c11804ac1cc9a57403b409528180c23ab86553004873094546733986008a71852442a2b68849027d140230e381e619d52005044952ba1849027d140230e381d5008c408d474e11a8d8008a408d2651d0abb71a152004d44952dfd999d52004d4415277e999d52004d4415277d30048a309253e32f216008a71852442a2bb96008a71852442a2b7a730804ce82544f843d71a152004d44953cce999d44080c22a0393a0288c8d26e48ce318a30804ac10a93da2bc2809127180a232b3829809127180a232b3827819d45080c226655ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] 5 7 w = true :=
  ⟨unpackHints 4 16 72 [
      (4, 0x110069214ca45e1258100cc8209253ea0abd118049b98aa453123e118048d18a93d30b7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 7, 5, 3, 0, 3, 1, 1, 0] 7 127 w = true :=
  ⟨unpackHints 4 16 72 [
      (15, 0x809127180a232b23728090e200d365140a989008a6185043a81f639890e200d165140a28320406ca84545e251290910200cb75181ab29008a408d1651d0b276008a71852442a2b55999d44080c22a0393b999d44080c22a034a0809127180a232b38288090e200d365140b328008a408d2651d0a63038c25ce88834a1a8b038c25ce88834a1a88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 5, 3, 0, 3, 1, 1, 0] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 5, 3, 0, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 7, 5, 3, 0, 3, 1, 1, 0] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (19, 0x121f551010332412e8011528204c33ab09a7011528204c33ab097f121f551010332412f7122145100e33240e69122145100e33240e0f122145100e33240e55122145100e33240f35122145100e33240d8e011528204c33ab0f41122145100e33240ebb122145100e33240d0f122146100e32e625dd011528204c33ab0e5c011528204c33ab0e16122146100e32e616dd122145100e33240f7d122145100e33240da5011528204c33ab0e6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 5, 3, 0, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (24, 0x1154408d164dd0ab501194408d15cdd1694011526185043a81f8701152408d4645d0a4f121d3200d165140a2a121d3200d165140a3c122127180a232b23a212213200cb75181a3e01194408d15cdd1691011526185043a81f6f121d3200d165140a2912215200cb74d81aa4122127180a232b235c121d5200d364540a9f121d3200d165140aed122127180a232b392512213200cb75181a6d40804ac24a79da274a01154408d164dd0b4201194408d372e11ab640804ac24a79da2aef0115271850436a278c01152408d4645d0a65121d5200d364540b64)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 5, 3, 0, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 5, 3, 0, 3, 1, 1, 0] 7 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 3, 0, 3, 1, 1, 0] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 3, 1, 1, 0] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 1, 1, 0] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 2, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 3, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 2, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 3, 1, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 1, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 1, 1, 0, 0, 2, 3, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 1, 0, 0, 2, 3, 1, 1, 0] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 2, 3, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 3, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 2, 0, 0, 2, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 0, 2, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 0, 2, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 0, 2, 3, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 2, 0, 0, 2, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 0, 2, 3, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0200
