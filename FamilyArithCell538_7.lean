import FamilyArithDefs538
namespace FamilyArith538
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option linter.all false
theorem part7 (h i : ℕ) (hh : 5≤h) (hi : i≤3*h) (b1 : ¬ (i = 0)) (b29 : ¬ (i = 1)) (b63 : ¬ (i = 2)) (b103 : ¬ (i < ((3 * h) - 6))) (b359 : (i = ((3 * h) - 6))) :
    e h (m2 h (rp2 h (lm h (e h (e h i))))) = xp h i := by
  have v360 : e h i = (3 * h) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_pos b359]
  rw [v360]
  have b361 : ¬ ((3 * h) = 0) := by clear b1 b29 b63 b103 b359; omega
  have b362 : ¬ ((3 * h) = 1) := by clear b1 b29 b63 b103 b359 b361; omega
  have b363 : ¬ ((3 * h) = 2) := by clear b1 b29 b63 b103 b359 b361 b362; omega
  have b364 : ¬ ((3 * h) < ((3 * h) - 6)) := by clear b1 b29 b63 b359 b361 b362 b363; omega
  have b365 : ¬ ((3 * h) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364; omega
  have b366 : ¬ ((3 * h) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365; omega
  have b367 : ¬ ((3 * h) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366; omega
  have b368 : ¬ ((3 * h) = ((3 * h) - 3)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367; omega
  have b369 : ¬ ((3 * h) = ((3 * h) - 2)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368; omega
  have b370 : ¬ ((3 * h) = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369; omega
  have v371 : e h (3 * h) = 2 := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_pos b359,if_neg b361,if_neg b362,if_neg b363,if_neg b364,if_neg b365,if_neg b366,if_neg b367,if_neg b368,if_neg b369,if_neg b370]
  rw [v371]
  have b372 : ¬ ((2 % 3) = 1) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370; omega
  have b373 : ¬ (2 = 0) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372; omega
  have b374 : ¬ (2 = (3 * h)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373; omega
  have b375 : ¬ (2 = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374; omega
  have b376 : ((2 % 3) = 2) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375; omega
  have b377 : ¬ (((h - ((2 - 2) / 3)) + (h + 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376; omega
  have b378 : ¬ ((((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376; omega
  have b379 : ¬ ((((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378; omega
  have b380 : ((((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)) < (h + 1)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b378 b379; omega
  have v381 : lm h 2 = ((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_pos b359,if_neg b361,if_neg b362,if_neg b363,if_neg b364,if_neg b365,if_neg b366,if_neg b367,if_neg b368,if_neg b369,if_neg b370,if_neg b372,if_neg b373,if_neg b374,if_neg b375,if_pos b376,if_neg b377,if_neg b378,if_neg b379,if_pos b380]
  rw [v381]
  have b382 : (((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) < ((3 * h) - 1)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b378 b379; omega
  have v383 : rp2 h ((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) = (((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_pos b359,if_neg b361,if_neg b362,if_neg b363,if_neg b364,if_neg b365,if_neg b366,if_neg b367,if_neg b368,if_neg b369,if_neg b370,if_neg b372,if_neg b373,if_neg b374,if_neg b375,if_pos b376,if_neg b377,if_neg b378,if_neg b379,if_pos b380,if_pos b382]
  rw [v383]
  have b384 : ¬ ((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) = (3 * h)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382; omega
  have b385 : ¬ ((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) < 2) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384; omega
  have v386 : m2 h (((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) = ((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_pos b359,if_neg b361,if_neg b362,if_neg b363,if_neg b364,if_neg b365,if_neg b366,if_neg b367,if_neg b368,if_neg b369,if_neg b370,if_neg b372,if_neg b373,if_neg b374,if_neg b375,if_pos b376,if_neg b377,if_neg b378,if_neg b379,if_pos b380,if_pos b382,if_neg b384,if_neg b385]
  rw [v386]
  have b387 : ¬ (((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 0) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385; omega
  have b388 : ¬ (((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 1) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385 b387; omega
  have b389 : ¬ (((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = 2) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b378 b379 b382 b384 b385 b387 b388; omega
  have b390 : ¬ (((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) < ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b378 b379 b380 b382 b384 b385 b387 b388; omega
  have b391 : ¬ (((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = ((3 * h) - 6)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b378 b379 b380 b382 b384 b385 b387 b388 b390; omega
  have b392 : ¬ (((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = ((3 * h) - 5)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b378 b379 b380 b382 b384 b385 b387 b388 b390 b391; omega
  have b393 : (((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = ((3 * h) - 4)) := by clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b378 b379 b380 b382 b384 b385 b387 b388 b390 b391 b392; omega
  have v394 : e h ((((3 * (h - (((h - ((2 - 2) / 3)) + (h + 3)) - ((2 * h) + 1)))) + 2) + 2) - 2) = ((3 * h) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_pos b359,if_neg b361,if_neg b362,if_neg b363,if_neg b364,if_neg b365,if_neg b366,if_neg b367,if_neg b368,if_neg b369,if_neg b370,if_neg b372,if_neg b373,if_neg b374,if_neg b375,if_pos b376,if_neg b377,if_neg b378,if_neg b379,if_pos b380,if_pos b382,if_neg b384,if_neg b385,if_neg b387,if_neg b388,if_neg b389,if_neg b390,if_neg b391,if_neg b392,if_pos b393]
  rw [v394]
  have b395 : ¬ ((i % 3) = 1) := by clear b1 b29 b63 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385 b387 b388 b389 b390 b391 b392 b393; omega
  have b396 : ¬ (i = ((3 * h) - 1)) := by clear b1 b29 b63 b103 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b384 b385 b387 b388 b389 b391 b392 b393 b395; omega
  have b397 : ¬ (i = (3 * h)) := by clear b1 b29 b63 b103 b361 b362 b363 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385 b387 b388 b389 b390 b391 b392 b393 b395 b396; omega
  have b398 : ((i % 3) = 0) := by clear b1 b29 b63 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385 b387 b388 b389 b390 b391 b392 b393 b396 b397; omega
  have b399 : ¬ ((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) < ((2 * h) + 1)) := by clear b1 b29 b63 b103 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385 b387 b388 b389 b390 b391 b392 b393 b395 b396 b397 b398; omega
  have b400 : ¬ (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) = 0) := by clear b1 b29 b63 b103 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385 b387 b388 b389 b390 b391 b392 b393 b395 b396 b397 b398; omega
  have b401 : (((((2 * (h - (i / 3))) + 1) + ((2 * h) - 3)) - ((2 * h) + 1)) = 1) := by clear b1 b29 b63 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385 b387 b388 b389 b390 b391 b392 b393 b395 b396 b397; omega
  have v402 : xp h i = ((3 * h) - 1) := by simp only [ite_true,ite_false,e,lm,rp2,m2,xp,if_neg b1,if_neg b29,if_neg b63,if_neg b103,if_pos b359,if_neg b361,if_neg b362,if_neg b363,if_neg b364,if_neg b365,if_neg b366,if_neg b367,if_neg b368,if_neg b369,if_neg b370,if_neg b372,if_neg b373,if_neg b374,if_neg b375,if_pos b376,if_neg b377,if_neg b378,if_neg b379,if_pos b380,if_pos b382,if_neg b384,if_neg b385,if_neg b387,if_neg b388,if_neg b389,if_neg b390,if_neg b391,if_neg b392,if_pos b393,if_neg b395,if_neg b396,if_neg b397,if_pos b398,if_neg b399,if_neg b400,if_pos b401]
  rw [v402]
  all_goals (clear b1 b29 b63 b103 b359 b361 b362 b363 b364 b365 b366 b367 b368 b369 b370 b372 b373 b374 b375 b376 b377 b378 b379 b380 b382 b384 b385 b387 b388 b389 b390 b391 b392 b393 b395 b396 b397 b398 b399 b400 b401; omega)
end FamilyArith538
